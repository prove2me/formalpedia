-- Prove2me | solution 1 for PurifMetrology.lemma_S1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:10:26.48852+00:00
-- url     : https://prove2.me/submissions/97396a3c-44eb-4f6b-a021-cf84d1dd0fce

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- Project onto one eigenvector on the system side to isolate a column of the
environmental coefficient matrix. -/
theorem recover (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix (Fin r) (Fin r) ℂ) (c j : Fin r) :
    (∑ a, star (e (Fin.castLE hrd j) θ a) * purU hrd lam e θ U (a,c)) =
      (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * U c j := by
  simp only [purU, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k : Fin r, (Real.sqrt (lam (Fin.castLE hrd k) θ) : ℂ) * U c k *
      (star (e (Fin.castLE hrd j) θ) ⬝ᵥ e (Fin.castLE hrd k) θ)
  · refine Fintype.sum_congr _ _ fun k => ?_
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Fintype.sum_congr _ _ fun a => ?_
    ring
  · simp [hS.orthonormal θ hθ, (Fin.castLE_injective hrd).eq_iff]

/-- No phase information beyond the overall phase is lost by purification. -/
theorem phaseEq (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {U V : Matrix (Fin r) (Fin r) ℂ}
    (hphase : PhaseEq (purU hrd lam e θ U) (purU hrd lam e θ V)) :
    PhaseEq U V := by
  obtain ⟨α, hα⟩ := hphase
  refine ⟨α, ?_⟩
  apply Matrix.ext
  intro c j
  have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')
  rw [← recover hrd hS hθ U c j, hα, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← recover hrd hS hθ V c j]
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_congr _ _ fun a => ?_
  ring

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

/-- Global phase cancels when tracing out the environment. -/
theorem rho_eq (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ S)
    (U U₀ : Matrix.unitaryGroup (Fin r) ℂ)
    (hphase : PhaseEq (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀)) : ρ θ = ρ θ₀ := by
  obtain ⟨α, hα⟩ := hphase
  let z := Complex.exp ((α : ℂ) * Complex.I)
  have hz : z * star z = 1 := by
    simp [Complex.mul_conj', z, Complex.norm_exp_ofReal_mul_I]
  apply Matrix.ext
  intro a b
  rw [← partialTrace hrd hS hθ U a b, ← partialTrace hrd hS hθ₀ U₀ a b, hα]
  refine Fintype.sum_congr _ _ fun c => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (z * star z) * (purU hrd lam e θ₀ U₀ (a,c) * star (purU hrd lam e θ₀ U₀ (b,c))) := by
      unfold z
      ring
    _ = _ := by rw [hz, one_mul]

end ZhouTrace

namespace ZhouCompact
open Matrix
open scoped Matrix.Norms.L2Operator

theorem unitaryCompact (r : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) := by
  let M := Matrix (Fin r) (Fin r) ℂ
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) (‖(1 : M)‖ + 1)).of_isClosed_subset
    isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : star U * U = 1 := hU.1
  have e : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [h] at e
  change ‖U‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ + 1
  nlinarith [sq_nonneg (‖U‖ - 1)]

end ZhouCompact

namespace ZhouS1
open Matrix PurifMetrology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The residual after projecting onto a unit vector has squared norm equal to
the infidelity. In particular, nonpositive infidelity forces equal rays. -/
theorem ray {n : Type*} [Fintype n] (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) (hf : infidelity u v ≤ 0) : PhaseEq u v := by
  let z := star v ⬝ᵥ u
  have hz : star u ⬝ᵥ v = star z := Matrix.star_dotProduct _ _
  have h : star (u - z • v) ⬝ᵥ (u - z • v) = (infidelity u v : ℂ) := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hu, hv, hz]
    simp only [infidelity, hz, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def, starRingEnd_self_apply]
    change 1 - z * (starRingEnd ℂ) z - ((starRingEnd ℂ) z * z -
      (starRingEnd ℂ) z * (z * 1)) = _
    ring
  have hn := dotProduct_star_self_nonneg (u - z • v)
  rw [h] at hn
  have hf0 : infidelity u v = 0 := le_antisymm hf (Complex.nonneg_iff.mp hn).1
  rw [hf0, Complex.ofReal_zero, dotProduct_star_self_eq_zero, sub_eq_zero] at h
  rw [infidelity, hz, norm_star] at hf0
  have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have ha := Complex.norm_mul_exp_arg_mul_I z
  rw [hz1, Complex.ofReal_one, one_mul] at ha
  exact ⟨z.arg, by rw [ha, h]⟩

/-- If a continuous loss is strictly positive on all bad pairs, compactness
gives a positive uniform threshold, also when there are no bad pairs. -/
theorem uniform {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {F : X → ℝ} (hc : ContinuousOn F K)
    {P : X → Prop} (ho : IsOpen {x | P x})
    (he : ∀ x ∈ K, F x ≤ 0 → P x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, F x < η → P x := by
  obtain ⟨η,hη,h⟩ := (hk.inter_right ho.isClosed_compl).exists_forall_le'
    (hc.mono Set.inter_subset_left) (a := 0)
    (fun x hx => lt_of_not_ge fun hle => hx.2 (he x hx.1 hle))
  exact ⟨η,hη,fun x hx hlt => by_contra fun hn => hlt.not_ge (h x ⟨hx,hn⟩)⟩

abbrev ParamU (m r : ℕ) := EuclideanSpace ℝ (Fin m) × Matrix.unitaryGroup (Fin r) ℂ

theorem s1 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ∀ κ₁ : ℝ, 0 < κ₁ → ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ closure Θ, ∀ θ₀ ∈ closure Θ, ∀ U U₀ : Matrix.unitaryGroup (Fin r) ℂ,
        infidelity (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀) < η →
          ‖θ - θ₀‖ < κ₁ ∧ dPU (U : Matrix (Fin r) (Fin r) ℂ) U₀ < κ₁ := by
  intro κ hκ
  let K : Set (ParamU m r) := closure Θ ×ˢ Set.univ
  let v := fun p : ParamU m r => purU hrd lam e p.1 p.2
  let F := fun p : (ParamU m r) × (ParamU m r) => infidelity (v p.1) (v p.2)
  let P := fun p : (ParamU m r) × (ParamU m r) => ‖p.1.1 - p.2.1‖ < κ ∧
    ∃ a : ℝ, ‖p.1.2.val - Complex.exp ((a : ℂ) * Complex.I) • p.2.2.val‖ < κ
  have := ZhouCompact.unitaryCompact r
  have hK : IsCompact K := hA.isBounded.isCompact_closure.prod isCompact_univ
  have hS := hA.regular.spectral
  have hv (i : Fin d × Fin r) : ContinuousOn (fun p : ParamU m r => v p i) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hmap : Set.MapsTo (fun p : ParamU m r => p.1) K Θd := fun _ hp => hA.closure_subset hp.1
    have hl := (hS.smooth_lam (Fin.castLE hrd j)).continuousOn.comp
      continuous_fst.continuousOn hmap
    have he := (hS.smooth_e (Fin.castLE hrd j) i.1).continuousOn.comp
      continuous_fst.continuousOn hmap
    exact ((Complex.continuous_ofReal.comp_continuousOn (hl.sqrt)).mul he).mul
      ((Matrix.entryLinearMap ℝ ℂ i.2 j).toContinuousLinearMap.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn
  have hc : ContinuousOn F (K ×ˢ K) := by
    unfold F infidelity dotProduct
    refine continuousOn_const.sub (ContinuousOn.pow (ContinuousOn.norm ?_) _)
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((hv i).comp continuous_fst.continuousOn (fun _ hp => hp.1)).star.mul
      ((hv i).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have ho : IsOpen {x | P x} := by
    simp only [P, Set.ofPred_and, Set.ofPred_exists]
    exact (isOpen_lt (by unfold ParamU; fun_prop) continuous_const).inter
      (isOpen_iUnion fun a => isOpen_lt (by unfold ParamU; fun_prop) continuous_const)
  have he : ∀ p ∈ K ×ˢ K, F p ≤ 0 → P p := by
    rintro ⟨⟨θ,U⟩,⟨θ₀,U₀⟩⟩ hp hf
    have hθ : θ ∈ Θd := hA.closure_subset hp.1.1
    have hθ₀ : θ₀ ∈ Θd := hA.closure_subset hp.2.1
    have hr := ray _ _ (ZhouTrace.norm hrd hS hθ U) (ZhouTrace.norm hrd hS hθ₀ U₀) hf
    have heq := hA.regular.injective hθ hθ₀ (ZhouTrace.rho_eq hrd hS hθ hθ₀ U U₀ hr)
    subst θ₀
    obtain ⟨a, ha⟩ := ZhouTrace.phaseEq hrd hS hθ hr
    exact ⟨by simpa using hκ, a, by simpa [ha] using hκ⟩
  obtain ⟨η,hη,h⟩ := uniform (hK.prod hK) hc ho he
  refine ⟨η,hη,?_⟩
  intro θ hθ θ₀ hθ₀ U U₀ hf
  obtain ⟨ht,a,ha⟩ := h ((θ,U),(θ₀,U₀)) ⟨⟨hθ,Set.mem_univ _⟩,⟨hθ₀,Set.mem_univ _⟩⟩ hf
  refine ⟨ht, lt_of_le_of_lt (ciInf_le ?_ a) ?_⟩
  · exact ⟨0, by rintro _ ⟨b,rfl⟩; exact norm_nonneg _⟩
  · rwa [opNorm, ← Matrix.cstar_norm_def]

end ZhouS1

open PurifMetrology Matrix

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ∀ κ₁ : ℝ, 0 < κ₁ → ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ closure Θ, ∀ θ₀ ∈ closure Θ, ∀ U U₀ : Matrix.unitaryGroup (Fin r) ℂ,
        infidelity (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀) < η →
          ‖θ - θ₀‖ < κ₁ ∧ dPU (U : Matrix (Fin r) (Fin r) ℂ) U₀ < κ₁ := by
  exact ZhouS1.s1 hrd Θ Θd ρ lam e hA
