-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.haar_overlap_concentration
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:42.871366+00:00
-- url     : https://prove2.me/submissions/89f96c68-fd2c-4083-9d4c-8dae5dfe28d8

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace RankOverlap

/-- Gamma domination for a scaled beta variable with integer parameters a+1 and b+1.
Both integrals use the unnormalized beta density. -/
theorem beta_mgf (a b : ℕ) (t : ℝ) (ht : t < 1) :
    (1-t)^(a+1) * (∫ x : ℝ in 0..1, exp (((a+b+2:ℕ):ℝ)*(t*x)) * (x^a * (1-x)^b)) ≤
      ∫ x : ℝ in 0..1, x^a * (1-x)^b := by
  let f (x : ℝ) := (1-t)*x/(1-t*x)
  let d (x : ℝ) := (1-t)/(1-t*x)^2
  let g (x : ℝ) := x^a*(1-x)^b
  have hn (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) : 0 < 1-t*x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    by_cases h : 0 ≤ t
    · linarith [mul_le_mul_of_nonneg_left hx.2 h]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt f (d x) x := by
    have h := (((hasDerivAt_id x).const_mul (1-t)).div
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul t)) (hn x hx).ne')
    convert h using 1 <;> first | rfl | (dsimp [d]; ring)
  have hc : ContinuousOn d (Set.uIcc (0:ℝ) 1) := by
    apply continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (hn x hx).ne')
  have hg : Continuous g := by unfold g; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv hd hc hg
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by simp [f,(sub_pos.mpr ht).ne']
  rw [h0,h1] at hsub
  change _ ≤ ∫ x in (0:ℝ)..1, g x
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) ..)
      (((hg.comp_continuousOn (fun x hx => (hd x hx).continuousAt.continuousWithinAt)).mul hc).intervalIntegrable)
  intro x hx
  have hh := hn x (Set.Icc_subset_uIcc hx)
  have he : exp (t*x) ≤ (1-t*x)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos _) hh, ← exp_neg]
    linarith [add_one_le_exp (-(t*x))]
  have hden : 1-f x = (1-x)/(1-t*x) := by unfold f; field_simp; ring
  have eq : (g ∘ f) x * d x =
      (1-t)^(a+1) * (((1-t*x)⁻¹)^(a+b+2) * (x^a*(1-x)^b)) := by
    simp only [Function.comp_apply,g,hden,f,d,div_pow,mul_pow,pow_add,pow_one,inv_pow]
    field_simp
  change _ ≤ (g ∘ f) x * d x
  rw [eq,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le he _) (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))) (pow_nonneg (sub_pos.mpr ht).le _)

theorem overlap_chernoff_rates (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    a^2/4 ≤ a - Real.log (1+a) ∧ a^2/2 ≤ -a - Real.log (1-a) := by
  have aux (s c : ℝ) (hpos : ∀ x ∈ Set.Icc 0 a, 0 < 1+s*x)
      (hslope : ∀ x ∈ Set.Icc 0 a, 0 ≤ s - s/(1+s*x) - c*(2*x)) :
      c*a^2 ≤ s*a - Real.log (1+s*a) := by
    let f (x : ℝ) := s*x - Real.log (1+s*x) - c*x^2
    have hd (x : ℝ) (hx : x ∈ Set.Icc 0 a) :
        HasDerivAt f (s - s/(1+s*x) - c*(2*x)) x := by
      have hl := ((hasDerivAt_id x).const_mul s).const_add 1
      have hd' := (((hasDerivAt_id x).const_mul s).sub (hl.log (hpos x hx).ne')).sub
        (((hasDerivAt_id x).pow 2).const_mul c)
      simpa [f, id_eq, Pi.sub_def] using hd'
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ hslope x (interior_subset hx))
    have he := hm (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha⟩)
      (show a ∈ Set.Icc 0 a from ⟨ha, le_rfl⟩) ha
    simp [f] at he
    linarith
  constructor
  · have h := aux 1 (1/4) (fun x hx => by linarith [hx.1]) (fun x hx => by
      have h : 0 < 1+x := by linarith [hx.1]
      simp only [one_mul]
      field_simp [h]
      nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])])
    simpa [div_eq_inv_mul] using h
  · have h := aux (-1) (1/2) (fun x hx => by linarith [hx.2]) (fun x hx => by
      have h : 0 < 1+ -x := by linarith [hx.2]
      simp only [neg_one_mul]
      field_simp [h]
      nlinarith [sq_nonneg x])
    simpa [div_eq_inv_mul, sub_eq_add_neg] using h

theorem rank_chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℕ) {K : ℕ} (X : Fin K → Ω → ℝ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (henv : ∀ i t, t < 1 → Integrable (fun ω => exp (t * X i ω)) μ ∧
      mgf (X i) μ t ≤ ((1-t)⁻¹)^p) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    μ.real {ω | ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)|} ≤ 2 * exp (-((p*K:ℕ):ℝ)*a^2/4) := by
  let S := ∑ i, X i
  have hi (t : ℝ) (ht : t < 1) : Integrable (fun ω => exp (t * S ω)) μ :=
    hind.integrable_exp_mul_sum hm (fun i _ => (henv i t ht).1)
  have mg (t : ℝ) (ht : t < 1) : mgf S μ t ≤ ((1-t)⁻¹)^(p*K) := by
    rw [show mgf S μ t = _ from hind.mgf_sum hm Finset.univ]
    simpa [pow_mul] using Finset.prod_le_prod (s := Finset.univ) (fun i _ => show 0 ≤ mgf (X i) μ t from mgf_nonneg)
      (fun i _ => (henv i t ht).2)
  have bound (b : ℝ) (hb : 0 < b) :
      exp (-((b-1)/b) * (((p*K:ℕ):ℝ)*b)) * mgf S μ ((b-1)/b) ≤
        exp (-((p*K:ℕ):ℝ)*(b-1-log b)) := by
    have ht : (b-1)/b < 1 := (div_lt_iff₀ hb).mpr (by linarith)
    have he : (1-(b-1)/b)⁻¹ = b := by field_simp; ring
    calc
      _ ≤ exp _ * ((1-(b-1)/b)⁻¹)^(p*K) := mul_le_mul_of_nonneg_left (mg _ ht) (exp_pos _).le
      _ = _ := by
        rw [he, ← exp_log hb, ← exp_nat_mul, ← exp_add]
        simp only [exp_log hb]
        congr 1
        field_simp
        ring
  obtain ⟨hr,hl⟩ := overlap_chernoff_rates a ha.le ha'
  have eU := (measure_ge_le_exp_mul_mgf (((p*K:ℕ):ℝ)*(1+a))
    (show 0 ≤ ((1+a)-1)/(1+a) by exact div_nonneg (by linarith) (by linarith)) (hi _ (by
      apply (div_lt_iff₀ (by positivity)).mpr; linarith))).trans (bound (1+a) (by linarith))
  have eL := (measure_le_le_exp_mul_mgf (((p*K:ℕ):ℝ)*(1-a))
    (show ((1-a)-1)/(1-a) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    (hi _ (by apply (div_lt_iff₀ (by linarith)).mpr; linarith))).trans (bound (1-a) (by linarith))
  let U := {ω | ((p*K:ℕ):ℝ)*(1+a) ≤ S ω}
  let L := {ω | S ω ≤ ((p*K:ℕ):ℝ)*(1-a)}
  have sub : {ω | ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)|} ⊆ U ∪ L := by
    intro ω h
    change ((p*K:ℕ):ℝ)*a < |(∑ i, X i ω) - (p*K:ℕ)| at h
    change _ ≤ S ω ∨ S ω ≤ _
    simp only [S, Finset.sum_apply]
    rcases lt_abs.mp h with h|h
    · left; linarith
    · right; linarith
  apply (measureReal_mono sub).trans ((measureReal_union_le U L).trans _)
  apply (add_le_add eU eL).trans
  have hk : (0:ℝ) ≤ ((p*K:ℕ):ℝ) := by positivity
  have up : exp (-((p*K:ℕ):ℝ)*(1+a-1-log (1+a))) ≤ exp (-((p*K:ℕ):ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hr)]
  have low : exp (-((p*K:ℕ):ℝ)*(1-a-1-log (1-a))) ≤ exp (-((p*K:ℕ):ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hl), mul_nonneg hk (sq_nonneg a)]
  linarith

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped Matrix.Norms.Elementwise

/-- Reduction of the published statement to the single Haar overlap MGF. -/
theorem haar_overlap_of_moments {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (D K p : ℕ)
    (hD : 0 < D) (hK : 0 < K) (hp : p ≤ D)
    (phi : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (_hHerm : P.IsHermitian) (_hProj : P * P = P) (hRank : P.trace.re = p)
    (U : Fin K → Omega → Matrix.unitaryGroup (Fin D) ℂ)
    (hMeas : ∀ k, Measurable (U k)) (hInd : iIndepFun U mu)
    (hHaar : ∀ k, Measure.map (U k) mu = QAlgorithms.Schur.unitaryHaar D)
    (hMoment : ∀ t : ℝ, t < 1 → mgf (fun V : Matrix.unitaryGroup (Fin D) ℂ =>
      (D:ℝ)*((V.val * pureDensity phi.val * V.valᴴ * P).trace.re))
      (QAlgorithms.Schur.unitaryHaar D) t ≤ ((1-t)⁻¹)^p)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    mu {w | |(∑ k, ((U k w : Matrix (Fin D) (Fin D) ℂ) * pureDensity phi.val *
      (U k w : Matrix (Fin D) (Fin D) ℂ)ᴴ * P).trace.re) /
      (K : ℝ) - (p : ℝ) / D| ≥ eps * p / D} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(K : ℝ) * p * eps ^ 2 / 6)) := by
  by_cases hp0 : p = 0
  · subst p
    simp
  have hp' : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let Y (V : Matrix.unitaryGroup (Fin D) ℂ) := (V.val * pureDensity phi.val * V.valᴴ * P).trace.re
  let F (V : Matrix.unitaryGroup (Fin D) ℂ) := (D:ℝ)*Y V
  have hc : Continuous F := by unfold F Y; fun_prop
  let X (k : Fin K) := F ∘ U k
  have hm (k) : Measurable (X k) := hc.measurable.comp (hMeas k)
  have hi := hInd.comp (fun _ => F) (fun _ => hc.measurable)
  have env (k : Fin K) (t : ℝ) (ht : t < 1) :
      Integrable (fun w => exp (t*X k w)) mu ∧ mgf (X k) mu t ≤ ((1-t)⁻¹)^p := by
    let H := fun V => exp (t*F V)
    have hH : Continuous H := by unfold H; fun_prop
    have hl : HasLaw (U k) (QAlgorithms.Schur.unitaryHaar D) mu := ⟨(hMeas k).aemeasurable,hHaar k⟩
    constructor
    · apply (integrable_map_measure (g := H) hH.aestronglyMeasurable (hMeas k).aemeasurable).mp
      exact hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hl.integral_comp (f := H) hH.aestronglyMeasurable).trans_le (hMoment t ht)
  let a := 5*eps/6
  have tail := rank_chernoff mu p X hi hm env a (by dsimp [a]; positivity) (by dsimp [a]; linarith)
  rw [← ofReal_measureReal (μ := mu)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono ?_).trans (tail.trans ?_)
  · intro w hw
    change eps*p/D ≤ |(∑ k, Y (U k w))/(K:ℝ) - (p:ℝ)/D| at hw
    change ((p*K:ℕ):ℝ)*a < |(∑ k, X k w) - ((p*K:ℕ):ℝ)|
    have eq : (∑ k, X k w) - ((p*K:ℕ):ℝ) = ((D:ℝ)*K)*((∑ k, Y (U k w))/(K:ℝ) - (p:ℝ)/D) := by
      simp only [X,F,Function.comp_apply, ← Finset.mul_sum,Nat.cast_mul]
      field_simp
    rw [eq,abs_mul, abs_of_pos (mul_pos hd hk)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hw (mul_pos hd hk).le)
    dsimp [a]; push_cast; field_simp; nlinarith [mul_pos (mul_pos heps hp') hk]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply exp_le_exp.mpr
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [a]; push_cast
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk.le hp'.le) (sq_nonneg eps)) (sub_nonneg.mpr hlog),
      mul_nonneg (mul_nonneg hk.le hp'.le) (sq_nonneg eps)]

end RankOverlap

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 MeasureTheory ProbabilityTheory Matrix
open MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise InnerProductSpace NNReal ENNReal
set_option maxHeartbeats 1000000
namespace RadialHaar
abbrev V (D : ℕ) := EuclideanSpace ℂ (Fin D)
abbrev U (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ
abbrev haar (D : ℕ) := QAlgorithms.Schur.unitaryHaar D
local instance (D : ℕ) : IsProbabilityMeasure (haar D) := ⟨Measure.haarMeasure_self⟩
def iso {D : ℕ} (A : U D) : V D ≃ₗᵢ[ℝ] V D :=
  let T := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)
  let B : unitary (V D →L[ℂ] V D) := ⟨T A.val, Unitary.map_mem T A.property⟩
  let u := Unitary.linearIsometryEquiv B
  { u.toLinearEquiv.restrictScalars ℝ with norm_map' := u.norm_map }
private theorem iso_mul {D : ℕ} (A B : U D) (x : V D) :
    iso (A*B) x = iso A (iso B x) := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (A.val*B.val) x = _
  rw [map_mul]; rfl
private theorem send {D : ℕ} (i : Fin D) (x : V D) (hx : ‖x‖=1) :
    ∃ A : U D, iso A ((EuclideanSpace.basisFun _ ℂ) i) = x := by
  let s : Set (Fin D) := {i}
  let v : Fin D → V D := fun _ => x
  have orth : Orthonormal ℂ (s.domRestrict v) := by
    apply orthonormal_iff_ite.mpr
    intro j k
    have h : j=k := Subtype.ext ((Set.mem_singleton_iff.mp j.property).trans (Set.mem_singleton_iff.mp k.property).symm)
    subst k
    simp [s,v,Set.domRestrict,inner_self_eq_norm_sq_to_K,hx]
  obtain ⟨b,hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [V])
  let e₀ := EuclideanSpace.basisFun (Fin D) ℂ
  let e := e₀.equiv b (Equiv.refl _)
  refine ⟨⟨_,e.toMatrix_mem_unitaryGroup e₀ e₀⟩,?_⟩
  have h := e.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr e₀.toBasis e₀.toBasis (e₀ i)
  have hh : e (e₀ i) = x := (OrthonormalBasis.equiv_apply_basis ..).trans (hb i (by simp [s]))
  apply WithLp.ofLp_injective 2
  exact h.trans (congrArg WithLp.ofLp hh)
local instance (D : ℕ) : CompactSpace (U D) := QAlgorithms.Schur.unitaryCompact D
local instance (D : ℕ) : SecondCountableTopology (U D) := by
  letI : SecondCountableTopology (Matrix (Fin D) (Fin D) ℂ) := inferInstanceAs (SecondCountableTopology (Fin D → Fin D → ℂ))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
private theorem right {D : ℕ} (A : U D) : (haar D).map (· * A) = haar D := by
  unfold haar QAlgorithms.Schur.unitaryHaar
  symm
  apply (haarMeasure_eq_iff _ _).mpr
  rw [Measure.map_apply (measurable_mul_const _) (by exact MeasurableSet.univ)]
  exact measure_univ (μ := haar D)
private theorem cont {D : ℕ} : Continuous (fun p : U D × V D => iso p.1 p.2) := by
  change Continuous (fun p : U D × V D => WithLp.toLp 2 (p.1.val *ᵥ p.2.ofLp))
  apply (PiLp.continuous_toLp ..).comp
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp ..).comp continuous_snd)
attribute [local irreducible] iso
private theorem fixed_cont {D : ℕ} (v : V D) : Continuous (fun A : U D => iso A v) := by
  let k : U D → U D × V D := fun A => (A,v)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  change Continuous ((fun p : U D × V D => iso p.1 p.2) ∘ k)
  exact Continuous.comp (g := fun p : U D × V D => iso p.1 p.2) (f := k) cont hk
private theorem smap {D : ℕ} (x : V D) : Measurable (fun p : U D × V D => ‖p.2‖ • iso p.1 x) := measurable_snd.norm.smul ((fixed_cont x).measurable.comp measurable_fst)
private theorem gmap {D : ℕ} : Measurable (fun p : U D × V D => iso p.1 p.2) := cont.measurable
private theorem orbit {D : ℕ} (i : Fin D) (x y : V D) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (haar D).map (fun A => iso A x) = (haar D).map (fun A => iso A y) := by
  have aux (z : V D) (hz : ‖z‖=1) :
      (haar D).map (fun A => iso A z) = (haar D).map (fun A => iso A ((EuclideanSpace.basisFun _ ℂ) i)) := by
    obtain ⟨B,rfl⟩ := send i z hz
    simp_rw [← iso_mul]
    exact (Measure.map_map (cont.comp (continuous_id.prodMk continuous_const)).measurable (measurable_mul_const B)).symm.trans (by rw [right]; rfl)
  exact (aux x hx).trans (aux y hy).symm

/-- An independent Gaussian radius times a Haar-rotated unit vector is standard Gaussian. -/
theorem synthesis {D : ℕ} (hd : 0<D) (x : V D) (hx : ‖x‖=1) :
    ((haar D).prod (stdGaussian (V D))).map (fun p : U D × V D => ‖p.2‖ • iso p.1 x) = stdGaussian (V D) := by
  let γ := stdGaussian (V D)
  let m := haar D
  haveI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (haar D))
  haveI : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure (stdGaussian (V D)))
  haveI : SFinite m := inferInstanceAs (SFinite (haar D))
  haveI : SFinite γ := inferInstanceAs (SFinite (stdGaussian (V D)))
  let F (p : U D × V D) := ‖p.2‖ • iso p.1 x
  let G (p : U D × V D) := iso p.1 p.2
  have hc (v : V D) : Continuous (fun A : U D => iso A v) := fixed_cont v
  have hf : Measurable F := smap x
  have hg : Measurable G := gmap
  have h (z : V D) : m.map (fun A => F (A,z)) = m.map (fun A => G (A,z)) := by
    by_cases hz : z=0
    · subst z; simp [F,G]
    let y := ‖z‖⁻¹ • z
    have hy : ‖y‖=1 := by simp [y,norm_smul,hz]
    have he : ‖z‖ • y = z := by simp [y,smul_smul,hz]
    have hor := congrArg (Measure.map (fun v : V D => ‖z‖ • v)) (orbit ⟨0,hd⟩ x y hx hy)
    have ms : Measurable (fun v : V D => ‖z‖ • v) := (continuous_const_smul (T := V D) ‖z‖).measurable
    rw [Measure.map_map ms (hc x).measurable,Measure.map_map ms (hc y).measurable] at hor
    change m.map _ = m.map _ at hor
    refine hor.trans ?_
    congr 1; funext A
    exact ((iso A).map_smul _ _).symm.trans (congrArg (iso A) he)
  ext s hs
  change (m.prod γ).map F s = γ s
  rw [Measure.map_apply hf hs,Measure.prod_apply_symm (hf hs)]
  calc
    _ = ∫⁻ z, m ((fun A => G (A,z)) ⁻¹' s) ∂γ := by
      apply lintegral_congr; intro z
      exact (Measure.map_apply ((hf.comp (measurable_id.prodMk measurable_const))) hs).symm.trans ((congrArg (fun ν : Measure (V D) => ν s) (h z)).trans (Measure.map_apply (hc z).measurable hs))
    _ = (m.prod γ) (G ⁻¹' s) := (Measure.prod_apply_symm (hg hs)).symm
    _ = _ := by
      rw [Measure.prod_apply (hg hs)]
      calc
        _ = ∫⁻ _ : U D, γ s ∂m := by
          apply lintegral_congr; intro A
          exact (Measure.map_apply (iso A).continuous.measurable hs).symm.trans (congrArg (fun ν : Measure (V D) => ν s) (stdGaussian_map (iso A)))
        _ = _ := by simp [m]
private abbrev J (D : ℕ) := (_i : Fin D) × Fin 2
private def basis (D : ℕ) := Pi.orthonormalBasis (fun _ : Fin D => Complex.orthonormalBasisOneI)
private def C {D : ℕ} (z : V D) := ((basis D).repr z).ofLp
private theorem cmeas {D : ℕ} : Measurable (@C D) := by unfold C; fun_prop
private theorem coordlaw (D : ℕ) :
    (stdGaussian (V D)).map C = Measure.pi (fun _ : J D => gaussianReal 0 1) := by
  change ((stdGaussian (V D)).map (WithLp.ofLp ∘ (basis D).repr)) = _
  rw [← Measure.map_map (by fun_prop) (basis D).repr.continuous.measurable, stdGaussian_map,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id
private theorem energy (D : ℕ) (z : V D) (i : Fin D) :
    ‖z i‖^2 = ∑ k : Fin 2, C z ⟨i,k⟩ ^ 2 := by
  rw [Fin.sum_univ_two]
  change ‖z i‖ ^ 2 = ((Complex.orthonormalBasisOneI.repr (z i)) 0)^2 + ((Complex.orthonormalBasisOneI.repr (z i)) 1)^2
  rw [Complex.orthonormalBasisOneI_repr_apply, Complex.sq_norm]
  simp [Complex.normSq_apply,sq]
private theorem radial_mean (D : ℕ) :
    Integrable (fun z : V D => ‖z‖^2) (stdGaussian _) ∧
    (∫ z : V D, ‖z‖^2 ∂stdGaussian _) = 2*D := by
  let γ := stdGaussian (V D)
  let X (j : J D) (z : V D) := C z j
  have laws (j) : HasLaw (X j) (gaussianReal 0 1) γ := by
    exact ⟨((measurable_pi_apply j).comp cmeas).aemeasurable,
      (Measure.map_map (measurable_pi_apply j) cmeas).symm.trans (by rw [coordlaw]; exact (measurePreserving_eval _ j).map_eq)⟩
  have lp := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have vi := variance_eq_sub (X := id) (μ := gaussianReal 0 1) lp
  rw [variance_id_gaussianReal] at vi
  change ((1:ℝ≥0):ℝ) = (∫ x : ℝ, x^2 ∂gaussianReal 0 1) - (∫ x,x ∂gaussianReal 0 1)^2 at vi
  have eq : (fun z : V D => ‖z‖^2) = fun z => ∑ j, X j z ^2 := by
    funext z; rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sigma]
    simp only [X,energy D z]
  have hi (j) : Integrable (fun z => X j z ^2) γ := by
    apply (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) (laws j).aemeasurable).mp
    rw [(laws j).map_eq]; exact lp.integrable_sq
  have he (j) : (∫ z, X j z ^2 ∂γ) = 1 :=
    ((laws j).integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans (by simpa [integral_id_gaussianReal] using vi.symm)
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  change (∫ z, ∑ j, X j z ^2 ∂γ) = _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp [he,J,Fintype.card_sigma,mul_comm]

/-- A quadratic observable of a Haar unit vector is dominated in exponential
moments by the same observable of a standard Gaussian with half-energy scaling. -/
theorem radial_jensen {D : ℕ} (hd : 0<D) (x : V D) (hx : ‖x‖=1)
    (q : V D → ℝ) (hc : Continuous q)
    (hq : ∀ (r : ℝ) (z : V D), q (r • z) = r^2*q z)
    (t : ℝ) (hi : Integrable (fun z => Real.exp (t*q z/2)) (stdGaussian (V D))) :
    (∫ A : U D, Real.exp (t*D*q (iso A x)) ∂haar D) ≤
      ∫ z, Real.exp (t*q z/2) ∂stdGaussian (V D) := by
  let γ := stdGaussian (V D)
  let m := haar D
  haveI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (haar D))
  haveI : IsProbabilityMeasure γ := inferInstanceAs (IsProbabilityMeasure (stdGaussian (V D)))
  haveI : SFinite m := inferInstanceAs (SFinite (haar D))
  haveI : SFinite γ := inferInstanceAs (SFinite (stdGaussian (V D)))
  let S (p : U D × V D) := ‖p.2‖ • iso p.1 x
  let F (p : U D × V D) := Real.exp (t*q (S p)/2)
  have cx : Continuous (fun A : U D => iso A x) := fixed_cont x
  have hS : Measurable S := smap x
  have law : HasLaw S γ (m.prod γ) := ⟨hS.aemeasurable,synthesis hd x hx⟩
  have iF : Integrable F (m.prod γ) := by
    apply (integrable_map_measure (g := fun z => Real.exp (t*q z/2)) (by fun_prop) hS.aemeasurable).mp
    rw [law.map_eq]; exact hi
  have eq := law.integral_comp (f := fun z => Real.exp (t*q z/2)) hi.aestronglyMeasurable
  change (∫ A : U D, _ ∂m) ≤ _
  rw [← eq,show (fun z => Real.exp (t*q z/2)) ∘ S = F from rfl,integral_prod _ iF]
  apply integral_mono_ae ((show Continuous (fun A : U D => Real.exp (t*D*q (iso A x))) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) iF.integral_prod_left
  filter_upwards [iF.prod_right_ae] with A hA
  let c := t*q (iso A x)/2
  have he (z : V D) : F (A,z) = Real.exp (c*‖z‖^2) := by
    unfold F S c; rw [hq]; congr 1; ring
  simp_rw [he] at hA ⊢
  have j := convexOn_exp.map_integral_le (μ := γ) Real.continuous_exp.continuousOn isClosed_univ
    (f := fun z : V D => c*‖z‖^2) (ae_of_all _ fun _ => Set.mem_univ _) ((radial_mean D).1.const_mul c) hA
  rw [integral_const_mul,(radial_mean D).2] at j
  rw [show t*D*q (iso A x) = c*(2*D) by unfold c; ring]
  exact j

open Real
theorem gaussian_half_square_mgf (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ, Real.exp (t*x^2/2) ∂gaussianReal 0 1) = (Real.sqrt (1-t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
    mul_assoc, ← Real.exp_add]
  simp_rw [show ∀ x : ℝ, -x^2/2 + t*x^2/2 = -((1-t)/2)*x^2 by intro x; ring]
  rw [integral_const_mul, integral_gaussian]
  have hh : Real.pi / ((1-t)/2) = (2*Real.pi)/(1-t) := by field_simp
  rw [hh, Real.sqrt_div (by positivity)]
  field_simp

def masked {D : ℕ} (s : Finset (Fin D)) (z : V D) := ∑ i ∈ s, ‖z i‖^2

theorem gaussian_mask (D : ℕ) (s : Finset (Fin D)) (t : ℝ) (ht : t < 1) :
    (∫ z : V D, exp (t*masked s z/2) ∂stdGaussian _) = (1-t)⁻¹^s.card := by
  classical
  let γ := stdGaussian (V D)
  let R := Measure.pi (fun _ : J D => gaussianReal 0 1)
  let h (j : J D) (v : ℝ) := exp ((if j.1 ∈ s then t else 0)*v^2/2)
  have eq (z : V D) : exp (t*masked s z/2) = ∏ j, h j (C z j) := by
    unfold h
    rw [← Real.exp_sum]
    congr 1
    rw [Fintype.sum_sigma]
    simp only [masked,energy D z,Finset.mul_sum,Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => ∑ k : Fin 2, (if i ∈ s then t else 0)*C z ⟨i,k⟩^2/2) (by intro i _ hi; simp [hi])]
    apply Finset.sum_congr rfl; intro i hi; simp [hi]
  simp_rw [eq]
  have hl : HasLaw (@C D) R γ := ⟨cmeas.aemeasurable,coordlaw D⟩
  rw [show (∫ z : V D, ∏ j, h j (C z j) ∂stdGaussian _) = (∫ g, ∏ j, h j (g j) ∂ R) from
    hl.integral_comp (f := fun g => ∏ j, h j (g j)) (by apply Continuous.aestronglyMeasurable; apply continuous_finsetProd; intro j _; unfold h; fun_prop)]
  rw [show R = _ from rfl,integral_fintype_prod_eq_prod (f := h),Fintype.prod_sigma]
  have m (i : Fin D) : (∏ k : Fin 2, ∫ v, h ⟨i,k⟩ v ∂gaussianReal 0 1) = if i ∈ s then (1-t)⁻¹ else 1 := by
    by_cases hi : i ∈ s
    · simp [h,hi,gaussian_half_square_mgf t ht,inv_pow,Real.sq_sqrt (sub_pos.mpr ht).le]
    · simp [h,hi]
  simp_rw [m]
  rw [← Finset.prod_filter]; simp

attribute [local semireducible] iso
private theorem conjugate {D : ℕ} (A : U D) (z : V D) :
    pureDensity (iso A z) = A.val * pureDensity z * A.valᴴ := by
  change vecMulVec (A.val *ᵥ z.ofLp) (star (A.val *ᵥ z.ofLp)) =
    A.val * vecMulVec z.ofLp (star z.ofLp) * A.valᴴ
  rw [mul_vecMulVec,vecMulVec_mul,star_mulVec]

private def payoff {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) (z : V D) := (pureDensity z * P).trace.re

private theorem diagonal_payoff {D p : ℕ} (P : Matrix (Fin D) (Fin D) ℂ)
    (hh : P.IsHermitian) (hp : P*P=P) (ht : P.trace.re = p) :
    ∃ (s : Finset (Fin D)) (W : U D), s.card=p ∧ ∀ z : V D, payoff P (iso W z) = masked s z := by
  classical
  let W := hh.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ (star W)
  let d := hh.eigenvalues
  have hd : T P = diagonal (fun i => (d i:ℂ)) := hh.conjStarAlgAut_star_eigenvectorUnitary
  have hi := congrArg T hp
  rw [map_mul,hd,diagonal_mul_diagonal] at hi
  have hval (i) : d i = 0 ∨ d i = 1 := by
    have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i i) hi
    simp only [diagonal_apply_eq] at h
    have h' : d i * d i = d i := by exact_mod_cast h
    by_cases hz : d i = 0
    · exact Or.inl hz
    · exact Or.inr (by apply (mul_right_inj' hz).mp; simpa using h')
  let s := Finset.univ.filter (fun i => d i = 1)
  have ind (i) : d i = if i ∈ s then 1 else 0 := by
    rcases hval i with h|h <;> simp [s,h]
  have htr := congrArg Complex.re hh.trace_eq_sum_eigenvalues
  change P.trace.re = (∑ i, (d i:ℂ)).re at htr
  have hsum : (p:ℝ) = ∑ i, d i := by simpa [ht] using htr
  refine ⟨s,W,?_,?_⟩
  · simp_rw [ind] at hsum
    exact_mod_cast (by simpa using hsum.symm : (s.card:ℝ) = p)
  · intro z
    unfold payoff
    rw [conjugate, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm W.val, Matrix.mul_assoc]
    have he : W.valᴴ*P*W.val = diagonal (fun i => (d i:ℂ)) := by simpa only [T,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using hd
    rw [he]
    simp [trace,mul_diagonal,pureDensity,Complex.mul_conj,ind,masked,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]

theorem haar_mgf {D p : ℕ} (hd : 0<D) (x : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hh : P.IsHermitian) (hp : P*P=P) (ht : P.trace.re = p) (t : ℝ) (h : t<1) :
    mgf (fun A : U D => (D:ℝ)*((A.val*pureDensity x.val*A.valᴴ*P).trace.re)) (haar D) t ≤ (1-t)⁻¹^p := by
  obtain ⟨s,W,hcard,he⟩ := diagonal_payoff P hh hp ht
  let F := fun z : V D => exp (t*payoff P z/2)
  have hc : Continuous (payoff P) := by
    unfold payoff pureDensity
    change Continuous (fun z : V D => (∑ i, ∑ j, (z i * (starRingEnd ℂ) (z j))*P j i).re)
    fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have law : HasLaw (iso W) (stdGaussian (V D)) (stdGaussian (V D)) :=
    ⟨(iso W).continuous.aemeasurable,stdGaussian_map _⟩
  have eq : (∫ z, F z ∂stdGaussian (V D)) = (1-t)⁻¹^p := by
    rw [← law.integral_comp hF.aestronglyMeasurable]
    change (∫ z : V D, exp (t*payoff P (iso W z)/2) ∂stdGaussian _) = _
    simp_rw [he]
    exact (gaussian_mask D s t h).trans (by rw [hcard])
  have hf : Integrable F (stdGaussian (V D)) := by
    by_contra hn
    rw [integral_undef hn] at eq
    exact (pow_pos (inv_pos.mpr (sub_pos.mpr h)) p).ne' eq.symm
  have hom (r : ℝ) (z : V D) : payoff P (r • z) = r^2 * payoff P z := by
    have e : pureDensity (r • z) = r^2 • pureDensity z := by
      ext i j
      simp [pureDensity,Complex.real_smul,smul_eq_mul,Complex.ofReal_pow,sq]
      <;> ring
    simp only [payoff,e,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [← eq]
  refine le_trans (le_of_eq ?_) (radial_jensen hd x.val x.property (payoff P) hc hom t hf)
  unfold mgf payoff
  simp_rw [conjugate,mul_assoc t]
end RadialHaar
end
open MeasureTheory ProbabilityTheory QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54
open scoped Matrix ENNReal
theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (D K p : ℕ)
    (hD : 0 < D) (hK : 0 < K) (hp : p ≤ D)
    (phi : RSPVector (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hHerm : P.IsHermitian) (hProj : P * P = P) (hRank : P.trace.re = p)
    (U : Fin K → Omega → Matrix.unitaryGroup (Fin D) ℂ)
    (hMeas : ∀ k, Measurable (U k)) (hInd : iIndepFun U mu)
    (hHaar : ∀ k, Measure.map (U k) mu = QAlgorithms.Schur.unitaryHaar D)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    mu {w | |(∑ k, ((U k w : Matrix (Fin D) (Fin D) ℂ) * pureDensity phi.val *
      (U k w : Matrix (Fin D) (Fin D) ℂ)ᴴ * P).trace.re) /
      (K : ℝ) - (p : ℝ) / D| ≥ eps * p / D} ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(K : ℝ) * p * eps ^ 2 / 6)) := RankOverlap.haar_overlap_of_moments mu D K p hD hK hp phi P hHerm hProj hRank U hMeas hInd hHaar
      (RadialHaar.haar_mgf hD phi P hHerm hProj hRank) eps heps hepsOne
