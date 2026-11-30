-- Prove2me | solution 1 for BosonicResources.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T19:13:28.625825+00:00
-- url     : https://prove2.me/submissions/eef2b2a6-b46e-4f5f-ae97-d3f3895950f5

import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
import Definitions.hex_91.hex_8e.Def_LogLogJam_IsCov
import Definitions.hex_71.hex_5d.Def_LogLogJam_Supplement_IsGaussQP
import Definitions.hex_22.hex_66.Def_LogLogJam_Vsq
import Mathlib
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Theorems.hex_8a.hex_f8.Thm_BosonicResources_nonadaptive_one_mode_upper
import Theorems.hex_ef.hex_18.Thm_LogLogJam_Supplement_squeezed_decoder
import Theorems.hex_b4.hex_98.Thm_LogLogJam_gaussian_seed_mass_one
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8
import Theorems.hex_3d.hex_04.Thm_LogLogJam_lemma_5_3
import Theorems.hex_42.hex_a1.Thm_LogLogJam_lemma_5_5
import Theorems.hex_54.hex_ed.Thm_LogLogJam_lemma_6_1
import Theorems.hex_68.hex_29.Thm_LogLogJam_physical_history_likelihood

section

open MeasureTheory ProbabilityTheory LogLogJam Matrix Set
open scoped ENNReal Matrix Function
noncomputable section
namespace GaussianBatch

/-- Maximum-likelihood envelope of one fixed joint Gaussian readout on the rotated squeezed family. -/
theorem gaussian_likelihood_envelope (l : ℝ) (hl : 1 < l) (k : ℕ) (hk : 1 ≤ k)
    (W : Q k → Q k → ℝ) (hW : IsCov k (Matrix.of W)) :
    ∫⁻ x, ⨆ θ : ℝ, ENNReal.ofReal (outDens k (VsqK l θ k + Matrix.of W) x) ≤
      1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((k:ℝ) * (4 * energy l - 2))) ^ (1/2:ℝ) := by
  let q (θ : ℝ) (x : Q k → ℝ) := outDens k (VsqK l θ k + Matrix.of W) x
  have reg (x : Q k → ℝ) : (∀ θ, 0 < q θ x) ∧ (∀ θ, q (θ+Real.pi) x = q θ x) ∧ ContDiff ℝ 1 (fun θ => q θ x) := by
    let H : Hist 1 := fun _ => ⟨k, W, x⟩
    have h := physical_history_likelihood l hl H (fun _ => hW)
    simpa only [histDens, Fin.prod_univ_one, obsDens, H, q] using h
  have hm (θ : ℝ) : Measurable (q θ) := by unfold q outDens dotProduct Matrix.mulVec; fun_prop
  have h := lemma_5_5 volume q (fun θ x => (reg x).1 θ) (fun θ x => (reg x).2.1 θ)
    (fun x => (reg x).2.2) hm (fun θ => gaussian_seed_mass_one l θ hl k W hW)
  refine h.trans ?_
  gcongr
  change ENNReal.ofReal (1 / Real.pi) * (∫⁻ θ in Ico 0 Real.pi, measFisher l k W θ) ≤ _
  calc _ ≤ ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal ((k:ℝ)*Real.pi*(4*energy l-2)) := by
         gcongr; exact (lemma_6_1 l hl.le k hk W hW).1
       _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

/-- The total success probability for finitely many disjoint hypotheses is bounded by the
maximum-likelihood envelope, for any randomized decision or measurable success regions. -/
theorem finite_experiment_sum {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {M : ℕ} (ν : Measure X) (q : Fin M → X → ℝ≥0∞) (hq : ∀ i, Measurable (q i))
    (K : Kernel X Y) [IsMarkovKernel K] (B : Fin M → Set Y) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (Disjoint on B)) (g : X → ℝ≥0∞) (hg : ∀ i x, q i x ≤ g x) :
    ∑ i, ((ν.withDensity (q i)).bind K) (B i) ≤ ∫⁻ x, g x ∂ν := by
  simp_rw [Measure.bind_apply (hB _) K.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul ν (hq _) (K.measurable_coe (hB _))]
  rw [← lintegral_finsetSum _ (fun i _ => ((hq i).mul (K.measurable_coe (hB i))))]
  apply lintegral_mono; intro x
  have hs : (∑ i, K x (B i)) ≤ 1 := by
    have hh := measure_iUnion (μ := K x) hdis hB
    rw [tsum_fintype] at hh; rw [← hh]; exact prob_le_one
  calc (∑ i, (q i * (fun x => K x (B i))) x) ≤ ∑ i, g x * (K x (B i)) := Finset.sum_le_sum (fun i _ => mul_le_mul_left (hg i x) _)
       _ = g x * (∑ i, K x (B i)) := (Finset.mul_sum ..).symm
       _ ≤ _ := by simpa using mul_le_mul_right hs (g x)

end GaussianBatch
end
end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open LogLogJam LogLogJam.Supplement BosonicLearn
open scoped Matrix ENNReal
open MeasureTheory Set
namespace GaussianBatch

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private def ix (i : Fin 1 ⊕ Fin 1) : Fin 2 := (qpIdx i).1

private lemma hix : Function.Injective ix := by
  rintro (a|a) (b|b) h <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private lemma phase_cap (l θ : ℝ) (hl : 1 ≤ l) :
    ((l/2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - (1/2:ℝ) • qpMat (VsqK l θ 1)).PosSemidef := by
  have hrot : rot θ * (rot θ)ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdiff : (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Vsq l θ).PosSemidef := by
    have hneg : 0 ≤ l-l⁻¹ := by linarith [inv_le_one_of_one_le₀ hl]
    have hd : (Matrix.diagonal ![0, l-l⁻¹] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      apply Matrix.PosSemidef.diagonal; intro i; fin_cases i <;> simp [hneg]
    have H := hd.mul_mul_conjTranspose_same (rot θ)
    have Heq : (Matrix.diagonal ![0, l-l⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) = l • 1 - !![l,0;0,l⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [Heq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,hrot] at H; exact H
  have h := (hdiff.submatrix ix).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  convert h using 1
  ext i j
  have hij : (ix i = ix j) ↔ i = j := hix.eq_iff
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply, smul_eq_mul,
    qpMat, VsqK, Matrix.kroneckerMap_apply, Matrix.one_apply, hij]
  have h1 : (qpIdx i).2 = (qpIdx j).2 := Subsingleton.elim _ _
  by_cases hij : i = j <;> simp [h1, ix, hij, Matrix.of_apply] <;> ring

private lemma pack_angles (l ε : ℝ) (hl : 1<l) (hE : 1 < energy l) (hε : 0<ε) (hε' : ε < 1/4)
    (M : ℕ) (hM : (M:ℝ)*(4*ε) ≤ energy l) :
    ∃ θ : Fin M → ℝ, Pairwise fun i j => 2*ε < trDist l (θ i) (θ j) := by
  induction M with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    have hstep : (m:ℝ)*(4*ε) < energy l := by push_cast at hM; nlinarith
    obtain ⟨θ,hθ⟩ := ih hstep.le
    let B (i : Fin m) := {t ∈ Ico 0 Real.pi | trDist l t (θ i) ≤ 2*ε}
    have hB (i : Fin m) : volume (B i) ≤ ENNReal.ofReal (4*Real.pi*ε/energy l) := by
      convert lemma_5_3 l (2*ε) (θ i) hl hE (by linarith) (by linarith) using 2 <;> ring
    have hsmall : volume (⋃ i, B i) < volume (Ico 0 Real.pi) := by
      apply lt_of_le_of_lt (measure_iUnion_fintype_le volume B)
      apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => hB i))
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.volume_Ico,sub_zero]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr
      rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < energy l)]
      nlinarith [mul_lt_mul_of_pos_right hstep Real.pi_pos]
    obtain ⟨a,ha,han⟩ : ∃ a ∈ Ico 0 Real.pi, a ∉ ⋃ i, B i := by
      by_contra! h; exact hsmall.not_ge (measure_mono h)
    have hnew (i : Fin m) : 2*ε < trDist l a (θ i) := by
      apply lt_of_not_ge; intro h; exact han (mem_iUnion.mpr ⟨i,ha,h⟩)
    refine ⟨Fin.snoc θ a, ?_⟩
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast u => intro _; simpa using hnew u
    | cast u =>
      induction j using Fin.lastCases with
      | last => intro _; simpa [trDist, add_comm] using hnew u
      | cast v => intro huv; simpa using hθ (fun h => huv (congrArg Fin.castSucc h))

/-- A finite angular packing of energy-bounded, one-mode squeezed states. -/
theorem single_mode_packing (l ε : ℝ) (hl : 1 < l) (hE : 1 < energy l)
    (hε : 0 < ε) (hε' : ε < 1/4) (M : ℕ) (hM : (M:ℝ)*(4*ε) ≤ energy l) :
    ∃ (θ : Fin M → ℝ) (ρ : Fin M → State (Occupation (Fin 1))),
      (∀ i, BosonicLearn.IsGaussianState (ρ i) 0 ((1/2:ℝ) • qpMat (VsqK l (θ i) 1))) ∧
      (∀ i, ((l/2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - (1/2:ℝ) • qpMat (VsqK l (θ i) 1)).PosSemidef) ∧
      Pairwise fun i j => ENNReal.ofReal (2*ε) < BosonicLearn.traceDist (ρ i).coefficients (ρ j).coefficients := by
  obtain ⟨θ, hθ⟩ := pack_angles l ε hl hE hε hε' M hM
  obtain ⟨D, -, hD, -, hdist, -⟩ := squeezed_decoder
  let r := Real.log l / 2
  have hl' : 0 < l := by linarith
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (Real.log_nonneg hl.le) (by norm_num)
  have hEl : Real.exp (2*r) = l := by rw [show 2*r = Real.log l by dsimp [r]; ring, Real.exp_log hl']
  refine ⟨θ, (fun i => D (r,θ i)), ?_, fun i => phase_cap l (θ i) hl.le, ?_⟩
  · intro i; have h := (hD r (θ i) hr).1.2
    have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*θ i : ℝ)*Complex.I)) =
        ((((l - 1) / (l + 1) : ℝ) * Complex.exp (2 * θ i * Complex.I)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext a b; fin_cases a; fin_cases b; simp [r,tanh_half_log l hl']
    unfold IsGaussQP at h; rw [hm,(lemma_4_8 l (θ i) hl.le 1).2] at h
    simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h
  · intro i j hij; rw [hdist _ _ _ hr,hEl]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (hθ hij)

end GaussianBatch
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn BosonicResources Matrix LogLogJam
open scoped ENNReal Matrix ComplexOrder
noncomputable section
namespace GaussianBatch
private lemma dens_diag {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    (X i i).im = 0 ∧ 0 ≤ (X i i).re := by
  classical
  have h := hX.2.1 {i} (Pi.single i 1)
  simpa using h

/-- A density operator is Hermitian: the quadratic form on vectors supported on `{i, j}` is real; test it on
`e_i + e_j` and on `e_i + i e_j`. -/
private lemma dens_herm {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    X j i = star (X i j) := by
  classical
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (dens_diag hX i).1).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := (dens_diag hX i).1
    have hjj := (dens_diag hX j).1
    have h1 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- A diagonal entry of a density array is the cast of its (real) real part. -/
private lemma dens_diag_eq {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    X i i = (((X i i).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using (dens_diag hX i).1)

/-- `z · conj z = |z|²`. -/
private lemma cplx_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- For a density array, `X_{uv} X_{vu} = |X_{uv}|²`. -/
private lemma dens_mul_swap {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (u v : A) :
    X u v * X v u = ((‖X u v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dens_herm hX u v, cplx_mul_star_self]

open scoped ComplexOrder in
/-- A density array is a positive semidefinite (infinite) matrix in Mathlib's sense: Hermitian, with a
non-negative quadratic form on finitely supported vectors. -/
private lemma dens_posSemidef {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) : X.PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    exact (dens_herm hX j i).symm
  · have h := hX.2.1 x.support x
    show (0 : ℂ) ≤ ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * X i j * x j
    rw [Complex.nonneg_iff]
    exact ⟨h.2, h.1.symm⟩

open scoped ComplexOrder in
/-- The `2 × 2` principal minors of a density array are non-negative: `|X_{uv}|² ≤ X_{uu} X_{vv}`. -/
private lemma dens_minor {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (u v : A) :
    ‖X u v‖ ^ 2 ≤ (X u u).re * (X v v).re := by
  have hM := (dens_posSemidef hX).submatrix ![u, v]
  have hdet := hM.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  rw [dens_mul_swap hX u v, dens_diag_eq hX u, dens_diag_eq hX v, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub] at hdet
  have h := (Complex.nonneg_iff.mp hdet).1
  rw [Complex.ofReal_re] at h
  linarith


/-- The Gaussian overlap with itself is at most the squared unit trace. -/
private lemma cov_det_min {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hG : IsGaussianState ρ μ S) :
    1 ≤ (S+S).det := by
  obtain ⟨hs,-,hr,h2,hpur⟩ := gaussian_overlap ρ ρ μ μ S S hG hG
  let X := ρ.coefficients
  have hX := ρ.density
  have hd : HasSum (fun u => (X u u).re) 1 := by
    have h := hX.2.2.1.hasSum; rwa [hX.2.2.2] at h
  have hr' (u) : Summable (fun v => ‖X u v‖^2) := by
    have h := hr u; simp_rw [dens_mul_swap hX] at h; exact Complex.summable_ofReal.mp h
  have hT (u) : ∑' v, X u v * X v u = ((∑' v, ‖X u v‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; apply tsum_congr; exact dens_mul_swap hX u
  change Summable (fun u => ∑' v, X u v * X v u) at h2
  simp_rw [hT] at h2
  have houter := Complex.summable_ofReal.mp h2
  have hrow (u) : ∑' v, ‖X u v‖^2 ≤ (X u u).re := by
    have h := (hr' u).tsum_le_tsum (fun v => dens_minor hX u v) (hd.summable.mul_left (X u u).re)
    calc ∑' v, ‖X u v‖^2 ≤ ∑' v, (X u u).re * (X v v).re := h
         _ = _ := (hd.mul_left (X u u).re).tsum_eq.trans (mul_one _)
  have H := houter.tsum_le_tsum hrow hd.summable
  rw [hd.tsum_eq] at H
  change ∑' u, ∑' v, X u v * X v u = _ at hpur
  simp_rw [hT] at hpur
  rw [← Complex.ofReal_tsum] at hpur
  have hp := congrArg Complex.re hpur
  simp only [Complex.ofReal_re,sub_self,zero_dotProduct,mul_zero,Real.exp_zero,mul_one] at hp
  rw [hp] at H
  have hpos := (hs.add hs).det_pos
  have hS := Real.sqrt_pos.mpr hpos
  have h1 := (div_le_iff₀ hS).mp H
  nlinarith [Real.sq_sqrt hpos.le]

private lemma hermitian_two_of_det_trace (A : Matrix (Fin 2) (Fin 2) ℂ) (hh : A.IsHermitian)
    (hd : 0 ≤ A.det.re) (ht : 0 ≤ A.trace.re) : A.PosSemidef := by
  have h1 := congrArg Complex.re hh.det_eq_prod_eigenvalues
  have h2 := congrArg Complex.re hh.trace_eq_sum_eigenvalues
  rw [Fin.prod_univ_two] at h1; rw [Fin.sum_univ_two] at h2
  change A.det.re = ((↑(hh.eigenvalues 0) : ℂ) * (↑(hh.eigenvalues 1) : ℂ)).re at h1
  change A.trace.re = ((↑(hh.eigenvalues 0) : ℂ) + (↑(hh.eigenvalues 1) : ℂ)).re at h2
  rw [← Complex.ofReal_mul,Complex.ofReal_re] at h1
  rw [← Complex.ofReal_add,Complex.ofReal_re] at h2
  rw [h1] at hd; rw [h2] at ht
  rw [hh.posSemidef_iff_eigenvalues_nonneg]
  intro i; fin_cases i
  · change 0 ≤ hh.eigenvalues 0; by_contra! h; have := nonpos_of_mul_nonneg_right hd h; linarith
  · change 0 ≤ hh.eigenvalues 1; by_contra! h; have := nonpos_of_mul_nonneg_left hd h; linarith

/-- The two-by-two Heisenberg condition for a one-mode Gaussian seed in quadrature order. -/
theorem one_seed {ρ : State (Occupation (Fin 1))} {μ : Fin 1 ⊕ Fin 1 → ℝ}
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hg : IsGaussianState ρ μ S) :
    let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm
    let R := (2:ℝ) • S.submatrix e e
    Rᵀ = R ∧ (R.map Complex.ofReal + Complex.I • (!![(0:ℂ),1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm
  let T := S.submatrix e e
  let R := (2:ℝ) • T
  change Rᵀ = R ∧ _
  have hs := (gaussian_overlap ρ ρ μ μ S S hg hg).1
  have hT : T.PosDef := hs.submatrix e.injective
  have hsR : Rᵀ = R := (hT.smul (show (0:ℝ)<2 by norm_num)).isHermitian.eq
  refine ⟨hsR,?_⟩
  let H := R.map Complex.ofReal + Complex.I • (!![(0:ℂ),1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ)
  change H.PosSemidef
  have hr (i j : Fin 2) : R j i = R i j := congrFun (congrFun hsR i) j
  have hh : H.IsHermitian := by
    apply Matrix.IsHermitian.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [H,hr (0:Fin 2) 1]
  have hd : 1 ≤ R.det := by
    have d := cov_det_min ρ μ S hg
    have e' : R = (S+S).submatrix e e := by ext i j; simp [R,T,two_smul]
    rw [e', Matrix.det_submatrix_equiv_self]; exact d
  apply hermitian_two_of_det_trace H hh
  · rw [Matrix.det_fin_two,hr (0:Fin 2) 1] at hd
    simpa [H, Matrix.det_fin_two, Complex.mul_re, hr (0:Fin 2) 1] using (show 0 ≤ R 0 0 * R 1 1 - (R 0 1 * R 0 1 + 1) by linarith )
  · have hR : R.PosDef := hT.smul (by norm_num)
    simp [H, Matrix.trace, Fin.sum_univ_two]; linarith [hR.diag_pos (i := (0:Fin 2)),hR.diag_pos (i := (1:Fin 2))]


private lemma block_psd {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d] [DecidableEq ι]
    (H : ι → Matrix d d ℂ) (h : ∀ i, (H i).PosSemidef) : (Matrix.blockDiagonal H).PosSemidef := by
  open scoped MatrixOrder in
    choose A ha using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
    have he : H = fun i => (A i)ᴴ * A i := funext ha
    rw [he,Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _

def orderOne : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm

def jointSeed {N : ℕ} (V : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Q N) (Q N) ℝ :=
  Matrix.blockDiagonal fun i => (2:ℝ) • (V i).submatrix orderOne orderOne

theorem jointSeed_valid {N : ℕ} (V : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (h : ∀ i, ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (V i)) : IsCov N (jointSeed V) := by
  let R i := (2:ℝ) • (V i).submatrix orderOne orderOne
  let O : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
  have hR (i) : (R i)ᵀ = R i ∧ ((R i).map Complex.ofReal + Complex.I • O).PosSemidef := by
    obtain ⟨ρ,hρ⟩ := h i; exact one_seed hρ
  constructor
  · unfold jointSeed; rw [Matrix.blockDiagonal_transpose]; exact congrArg Matrix.blockDiagonal (funext (fun i => (hR i).1))
  · convert block_psd (fun i => (R i).map Complex.ofReal + Complex.I • O) (fun i => (hR i).2) using 1
    ext ⟨u,i⟩ ⟨v,j⟩
    by_cases hij : i = j
    · subst j; fin_cases u <;> fin_cases v <;> simp [jointSeed, R, O, Omega, Matrix.kroneckerMap_apply, Matrix.map_apply]
    · simp [jointSeed, R, O, Omega, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.blockDiagonal_apply, hij]

end GaussianBatch
end
end

section
open Matrix MeasureTheory ProbabilityTheory LogLogJam
open scoped ENNReal Matrix
noncomputable section
namespace GaussianBatch

abbrev Raw := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)

def ord : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (@finSumFinEquiv 1 1).symm

def flat {N : ℕ} (x : Fin N → Raw) : EuclideanSpace ℝ (Q N) :=
  WithLp.toLp 2 (fun p => x p.2 (ord p.1))

def unpack {N : ℕ} (y : EuclideanSpace ℝ (Q N)) (t : Fin N) : Raw :=
  WithLp.toLp 2 (fun i => y (ord.symm i,t))

theorem measurable_flat {N : ℕ} : Measurable (flat (N := N)) := by unfold flat; fun_prop

theorem measurable_unpack {N : ℕ} : Measurable (unpack (N := N)) := by unfold unpack; fun_prop

private lemma flat_inner {N : ℕ} (x : Fin N → Raw) (z : EuclideanSpace ℝ (Q N)) :
    inner ℝ (flat x) z = ∑ i, inner ℝ (x i) (unpack z i) := by
  simp only [PiLp.inner_apply,flat,unpack,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp ord (fun a => inner ℝ (x i a) (z (ord.symm a,i))))

private lemma block_quad {N : ℕ} (A : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Q N)) :
    z ⬝ᵥ Matrix.blockDiagonal (fun i => (A i).submatrix ord ord) *ᵥ z =
      ∑ i, WithLp.ofLp (unpack z i) ⬝ᵥ (A i) *ᵥ WithLp.ofLp (unpack z i) := by
  simp only [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type, Matrix.blockDiagonal_apply, Matrix.submatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [← Equiv.sum_comp ord (fun a => (unpack z i) a * ∑ b, A i a b * (unpack z i) b)]
  unfold unpack; simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl; intro a _
  congr 1

private lemma block_psdr {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq ι] [DecidableEq d]
    (A : ι → Matrix d d ℝ) (h : ∀ i, (A i).PosSemidef) : (Matrix.blockDiagonal A).PosSemidef := by
  open scoped MatrixOrder in
    choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
    have he : A = fun i => (B i)ᴴ * B i := funext hB
    rw [he,Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Flattening independent two-dimensional Gaussian observations makes one centered
Gaussian with block-diagonal covariance in the q-then-p ordering. -/
theorem flatten_product {N : ℕ} (A : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (h : ∀ i, (A i).PosSemidef) :
    (Measure.pi (fun i => multivariateGaussian (0 : Raw) (A i))).map flat =
    multivariateGaussian 0 (Matrix.blockDiagonal (fun i => (A i).submatrix ord ord)) := by
  let D := Matrix.blockDiagonal (fun i => (A i).submatrix ord ord)
  have hD := block_psdr (fun i => (A i).submatrix ord ord) (fun i => (h i).submatrix _)
  apply Measure.ext_of_charFun; funext z
  rw [charFun_apply, integral_map measurable_flat.aemeasurable (by fun_prop)]
  simp_rw [flat_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : Raw) => Complex.exp ((inner ℝ x (unpack z i) : ℂ) * Complex.I))]
  change (∏ i, charFun (multivariateGaussian 0 (A i)) (unpack z i)) = _
  simp_rw [charFun_multivariateGaussian (h _), charFun_multivariateGaussian hD, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]; congr 1
  rw [block_quad,Complex.ofReal_sum,Finset.sum_div,Finset.sum_neg_distrib]


open scoped ComplexOrder
private theorem outcome_posDef (lam θ : ℝ) (hlam : 1 < lam) (k : ℕ)
    (W : Q k → Q k → ℝ) (hW : IsCov k (Matrix.of W)) :
    (VsqK lam θ k + Matrix.of W).PosDef := by
  have hrot : (rot θ).det = 1 := by
    simp [rot, det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hU : IsUnit (rot θ) := (isUnit_iff_isUnit_det _).mpr (by simp [hrot])
  have hdiag : (diagonal ![lam, lam⁻¹]).PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i <;> simp <;> positivity
  have hV : (Vsq lam θ).PosDef := by
    have h := hdiag.mul_mul_conjTranspose_same (B := rot θ)
      (vecMul_injective_of_isUnit hU)
    have heq : diagonal ![lam, lam⁻¹] = !![lam,0;0,lam⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simpa [Vsq, heq, conjTranspose_eq_transpose_of_trivial] using h
  apply PosDef.add_posSemidef (hV.kronecker (PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef))
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hW.1
  · intro v
    have h := (Complex.nonneg_iff.mp (hW.2.dotProduct_mulVec_nonneg (fun i => (v i : ℂ)))).1
    simpa [dotProduct, Matrix.mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum] using h


/-- The Lebesgue density used for a LogLogJam batch is precisely the coordinate
law of the Gaussian in the physical covariance convention. -/
private theorem gaussian_batch_map {N : ℕ} (D : Matrix (Q N) (Q N) ℝ) (hD : D.PosDef) :
    (volume.withDensity (fun y => ENNReal.ofReal (outDens N D y))).map (WithLp.toLp 2) =
      multivariateGaussian 0 ((1/2:ℝ) • D) := by
  have hpd := hD.smul (show (0:ℝ)<1/2 by norm_num)
  rw [BosonicResources.multivariateGaussian_density 0 _ hpd]
  let g (y : EuclideanSpace ℝ (Q N)) := ENNReal.ofReal (outDens N D (WithLp.ofLp y))
  have eq : (fun x : EuclideanSpace ℝ (Q N) => ENNReal.ofReal
      (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card (Q N) * ((1/2:ℝ) • D).det) *
       Real.exp (-(1/2) * ((WithLp.ofLp x - WithLp.ofLp (0 : EuclideanSpace ℝ (Q N))) ⬝ᵥ
         (((1/2:ℝ) • D)⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp (0 : EuclideanSpace ℝ (Q N)))))))) = g := by
    funext x
    have hc : Fintype.card (Q N) = 2*N := by simp [Q]
    have hn : Real.sqrt ((2*Real.pi)^Fintype.card (Q N) * ((1/2:ℝ) • D).det) = Real.pi^N * Real.sqrt D.det := by
      rw [Matrix.det_smul, ← mul_assoc, ← mul_pow, show 2*Real.pi*(1/2) = Real.pi by ring, hc,
        Nat.mul_comm 2 N, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hi : (((1/2:ℝ) • D)⁻¹) = (2:ℝ) • D⁻¹ := by
      have : Invertible (1/2:ℝ) := invertibleOfNonzero (by norm_num)
      rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne')]; norm_num [invOf_eq_inv]
    rw [hn,hi]; simp only [WithLp.ofLp_zero,sub_zero,g,outDens]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; ring_nf
  rw [eq]
  ext s hs; rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs, withDensity_apply _ ((by fun_prop : Measurable (@WithLp.toLp 2 (Q N → ℝ))) hs)]
  exact (PiLp.volume_preserving_toLp (Q N)).setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (Q N → ℝ)).measurableEmbedding g s


open LogLogJam.Supplement

private theorem batch_cov {N : ℕ} (l θ : ℝ) (V : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Matrix.blockDiagonal (fun t => (((1/2:ℝ) • qpMat (VsqK l θ 1)) + V t).submatrix ord ord) =
      (1/2:ℝ) • (VsqK l θ N + jointSeed V) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  have hu (a : Fin 2) : (qpIdx (ord a)).1 = a := by fin_cases a <;> rfl
  have h0 (a : Fin 2) : (qpIdx (ord a)).2 = 0 := Subsingleton.elim _ _
  by_cases hij : i = j
  · subst j
    simp [jointSeed, show orderOne = ord from rfl, Matrix.submatrix_apply, qpMat, VsqK, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, hu]; rw [Matrix.one_apply, if_pos (Subsingleton.elim _ _)]; ring
  · simp [jointSeed, ord, orderOne, Matrix.blockDiagonal_apply, hij, VsqK, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]

/-- The full transcript at fixed seed is the pushforward of the LogLogJam joint
Lebesgue density under a single measurable reconstruction, simultaneously for all angles. -/
theorem frozen_batch_law {N : ℕ} (l θ : ℝ) (hl : 1<l) (V : Fin N → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (hV : IsCov N (jointSeed V))
    (hA : ∀ t, (((1/2:ℝ) • qpMat (VsqK l θ 1)) + V t).PosSemidef) :
    Measure.pi (fun t => multivariateGaussian (0 : Raw) (((1/2:ℝ) • qpMat (VsqK l θ 1)) + V t)) =
      (volume.withDensity (fun y => ENNReal.ofReal (outDens N (VsqK l θ N + jointSeed V) y))).map
        (fun y => unpack (WithLp.toLp 2 y)) := by
  let P := Measure.pi (fun t => multivariateGaussian (0 : Raw) (((1/2:ℝ) • qpMat (VsqK l θ 1)) + V t))
  let D := VsqK l θ N + jointSeed V
  have hD := outcome_posDef l θ hl N (jointSeed V) hV
  have hF := flatten_product (fun t => ((1/2:ℝ) • qpMat (VsqK l θ 1)) + V t) hA
  rw [batch_cov] at hF
  have hid : unpack ∘ flat (N := N) = id := by
    funext x i; ext a; simp [unpack,flat]
  change P = _
  calc P = (P.map flat).map unpack := by rw [Measure.map_map measurable_unpack measurable_flat,hid,Measure.map_id]
       _ = _ := by rw [show P.map flat = _ from hF, ← gaussian_batch_map D hD, Measure.map_map measurable_unpack (by fun_prop)]; rfl

end GaussianBatch
end
end

section
open LogLogJam
open scoped ENNReal
namespace SingleModeConverse
theorem packing_arithmetic (E ε : ℝ) (hE : 8 ≤ E) (hε : 0<ε) (hs : ε<1/16) (N : ℕ)
    (M : ℕ) (hm : M = ⌊energy (2*E)/(4*ε)⌋₊)
    (h : (M:ℝ≥0∞) * ENNReal.ofReal (2/3) ≤
      1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((N:ℝ) * (4*energy (2*E)-2)))^(1/2:ℝ)) :
    (1/100000:ℝ)*(E/ε^2) ≤ N := by
  let g := energy (2*E)
  have hge : E/2 ≤ g := by
    dsimp [g,energy]
    have hi : 0 ≤ (2*E)⁻¹ := by positivity
    linarith
  have hgp : 0<g := by linarith
  have hN : 0 ≤ (N:ℝ)*(4*g-2) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have ht := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr h
  change (↑M * ENNReal.ofReal (2/3)).toReal ≤ (1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((N:ℝ)*(4*g-2)))^(1/2:ℝ)).toReal at ht
  rw [ENNReal.toReal_add (by simp) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_ofReal hN,← Real.sqrt_eq_rpow] at ht
  norm_num only [ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)] at ht
  have hf : g/(4*ε) < (M:ℝ)+1 := hm ▸ Nat.lt_floor_add_one _
  have hm' : g < ((M:ℝ)+1)*(4*ε) := (div_lt_iff₀ (by positivity)).mp hf
  have hb : (M:ℝ)* (2/3:ℝ) ≤ 1+4*Real.sqrt ((N:ℝ)*(4*g-2)) :=
    ht.trans (by gcongr; exact Real.pi_lt_four.le)
  have hgsmall : g ≤ 48*ε*Real.sqrt ((N:ℝ)*(4*g-2)) := by
    have hp := mul_le_mul_of_nonneg_right hb hε.le
    nlinarith
  have sq := (sq_le_sq₀ hgp.le (by positivity)).mpr hgsmall
  have hsqrt := Real.sq_sqrt hN
  have hh : g^2 ≤ g*(9216*ε^2*N) := by
    calc g^2 ≤ (48*ε)^2 * (Real.sqrt ((N:ℝ)*(4*g-2)))^2 := by nlinarith only [sq]
         _ = (48*ε)^2*((N:ℝ)*(4*g-2)) := by rw [hsqrt]
         _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) N)]
  have hg' : g ≤ 9216*ε^2*N := (mul_le_mul_iff_right₀ hgp).mp (by nlinarith only [hh])
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hε)]
  nlinarith [mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) N)]
end SingleModeConverse
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Function
open BosonicLearn BosonicResources GaussianBatch LogLogJam LogLogJam.Supplement
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
noncomputable section
namespace SingleModeConverse
private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  let f : NuclearExpansion (-X) := {
    left := fun k => -e.left k
    right := e.right
    summable := by simpa using e.summable
    coefficients := by
      intro i j
      change -(X i j) = ∑' k, -(e.left k i) * star (e.right k j)
      simp only [e.coefficients i j, neg_mul, tsum_neg] }
  exact (iInf_le _ f).trans (le_of_eq (by simp [f]))

private theorem traceDist_comm' {I : Type} (X Y : Matrix I I ℂ) :
    traceDist X Y = traceDist Y X := by
  have h (A B : Matrix I I ℂ) : traceDist A B ≤ traceDist B A := by
    unfold traceDist
    have h := traceSize_neg_le (B - A)
    rw [neg_sub] at h
    gcongr
  exact le_antisymm (h X Y) (h Y X)

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho


private theorem disjoint_traceBalls {I : Type} (ε : ℝ) (hε : 0 ≤ ε) (ρ τ : State I)
    (h : ENNReal.ofReal (2 * ε) < traceDist ρ.coefficients τ.coefficients) :
    Disjoint {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε}
      {σ : State I | traceDist σ.coefficients τ.coefficients ≤ ENNReal.ofReal ε} := by
  apply Set.disjoint_left.mpr
  intro σ hρ hτ
  apply h.not_ge
  calc
    traceDist ρ.coefficients τ.coefficients ≤
      traceDist ρ.coefficients σ.coefficients + traceDist σ.coefficients τ.coefficients :=
      traceDist_triangle _ _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (by rw [traceDist_comm']; exact hρ) hτ
    _ = ENNReal.ofReal (2 * ε) := by rw [two_mul, ENNReal.ofReal_add hε hε]

private theorem envelope_all (l : ℝ) (hl : 1<l) (N : ℕ) (W : Q N → Q N → ℝ) (hW : IsCov N (Matrix.of W)) :
    ∫⁻ x, ⨆ θ : ℝ, ENNReal.ofReal (outDens N (VsqK l θ N + Matrix.of W) x) ≤
      1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((N:ℝ) * (4*energy l-2)))^(1/2:ℝ) := by
  cases N with
  | succ k => exact gaussian_likelihood_envelope l hl _ (by omega) W hW
  | zero =>
    have he (θ : ℝ) : VsqK l θ 0 = VsqK l 0 0 := Subsingleton.elim _ _
    simp_rw [he, iSup_const]
    rw [gaussian_seed_mass_one l 0 hl 0 W hW]
    exact le_self_add
private theorem total_bound (l ε : ℝ) (hl : 1<l) (hε : 0 ≤ ε) {N M : ℕ}
    {Λ : Type} [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
    (est : Kernel (Λ × (Fin N → Raw)) (State (Occupation (Fin 1)))) [IsMarkovKernel est]
    (θ : Fin M → ℝ) (ρ : Fin M → State (Occupation (Fin 1)))
    (hg : ∀ i, IsGaussianState (ρ i) 0 ((1/2:ℝ) • qpMat (VsqK l (θ i) 1)))
    (hd : Pairwise fun i j => ENNReal.ofReal (2*ε) < traceDist (ρ i).coefficients (ρ j).coefficients) :
    ∑ i, nonadaptiveSuccess Sch est (ρ i).coefficients ε ≤
      1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((N:ℝ) * (4*energy l-2)))^(1/2:ℝ) := by
  classical
  let _ := Sch.seedLaw_prob
  let _ (i : Fin M) := Sch.outcome_markov (ρ i).coefficients
  let B (i : Fin M) := {σ : State (Occupation (Fin 1)) | traceDist σ.coefficients (ρ i).coefficients ≤ ENNReal.ofReal ε}
  have hm (i) : MeasurableSet (B i) := measurableSet_traceBall _ _ hε
  have hd' : Pairwise (Disjoint on B) := fun i j hij => disjoint_traceBalls _ hε _ _ (hd hij)
  unfold nonadaptiveSuccess
  rw [← lintegral_finsetSum _ (fun i _ => (est.measurable_coe (hm i)).lintegral_kernel_prod_right' (κ := Sch.outcome (ρ i).coefficients))]
  apply le_trans (lintegral_mono (g := fun _ => 1 + ENNReal.ofReal Real.pi * (ENNReal.ofReal ((N:ℝ) * (4*energy l-2)))^(1/2:ℝ)) ?_)
  · simp
  intro ω
  choose V hV using Sch.povm_gaussian ω
  have seeds (t) : ∃ σ, IsGaussianState σ 0 (V t) := by
    obtain ⟨s,hs,-⟩ := hV t; exact ⟨s 0, hs 0⟩
  have hW := jointSeed_valid V seeds
  let f (y : Q N → ℝ) := unpack (WithLp.toLp 2 y)
  have hf : Measurable f := measurable_unpack.comp (by fun_prop)
  let K := est.comap (fun y => (ω,f y)) (measurable_const.prodMk hf)
  let q (i : Fin M) (y : Q N → ℝ) := ENNReal.ofReal (outDens N (VsqK l (θ i) N + jointSeed V) y)
  have hq i : Measurable (q i) := by unfold q outDens dotProduct Matrix.mulVec; fun_prop
  have law (i) : Sch.outcome (ρ i).coefficients ω = (volume.withDensity (q i)).map f := by
    rw [Sch.outcome_born _ (ρ i).density]
    simp_rw [gaussian_measurement_law _ (V _) (hV _) _ 0 _ (hg i)]
    apply frozen_batch_law l (θ i) hl V hW
    intro t; obtain ⟨s,hs⟩ := seeds t
    exact ((gaussian_overlap _ _ _ _ _ _ (hg i) hs).1.add (gaussian_overlap _ _ _ _ _ _ (hg i) hs).2.1).posSemidef
  have single (i) : ∫⁻ y, est (ω,y) (B i) ∂Sch.outcome (ρ i).coefficients ω =
      ((volume.withDensity (q i)).bind K) (B i) := by
    rw [law, Measure.bind_apply (hm i) K.measurable.aemeasurable, lintegral_map]
    · rfl
    · exact (est.measurable_coe (hm i)).comp (measurable_const.prodMk measurable_id)
    · exact hf
  change (∑ i, ∫⁻ y, est (ω,y) (B i) ∂Sch.outcome (ρ i).coefficients ω) ≤ _
  simp_rw [single]
  exact (finite_experiment_sum volume q hq K B hm hd' _ (fun i y => le_iSup (fun φ : ℝ =>
    ENNReal.ofReal (outDens N (VsqK l φ N + jointSeed V) y)) (θ i))).trans (envelope_all l hl N (jointSeed V) hW)

end SingleModeConverse

open SingleModeConverse
private theorem verified_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∀ E : ℝ, E₀ ≤ E → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (Λ : Type) [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
        (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
        IsMarkovKernel est →
        (∀ (ρ : State (Occupation (Fin 1))) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
          IsGaussianState ρ 0 S →
          (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) →
        c * (E / ε ^ 2) ≤ N := by
  refine ⟨1/100000, by norm_num, 1/16, by norm_num, 8, ?_⟩
  intro E hE ε hε hs N Λ m Sch est hest hlearn
  let M := ⌊energy (2*E)/(4*ε)⌋₊
  have hl : 1<2*E := by linarith
  have he : 1<energy (2*E) := by
    dsimp [energy]
    have hi : 0 ≤ (2*E)⁻¹ := by positivity
    linarith
  have hm : (M:ℝ)*(4*ε) ≤ energy (2*E) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0 ≤ energy (2*E)/(4*ε)))
  obtain ⟨θ,ρ,hg,hcap,hd⟩ := single_mode_packing (2*E) ε hl he hε (by linarith) M hm
  have hi (i) : ENNReal.ofReal (2/3) ≤ nonadaptiveSuccess Sch est (ρ i).coefficients ε :=
    hlearn (ρ i) _ (hg i) (by simpa only [mul_div_cancel_left₀ E (two_ne_zero : (2:ℝ) ≠ 0)] using hcap i)
  have H := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)).trans (total_bound (2*E) ε hl hε.le Sch est θ ρ hg hd)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  exact packing_arithmetic E ε hE hε hs N M rfl H

end
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources
theorem solution :
    (∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∀ E : ℝ, E₀ ≤ E → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (Λ : Type) [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
        (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
        IsMarkovKernel est →
        (∀ (ρ : State (Occupation (Fin 1))) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
          IsGaussianState ρ 0 S →
          (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) →
        c * (E / ε ^ 2) ≤ N) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, (N : ℝ) ≤ C * (E * Real.log E / ε ^ 2) ∧
        ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
          (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
          IsMarkovKernel est ∧
          ∀ (ρ : State (Occupation (Fin 1))) (μ : Fin 1 ⊕ Fin 1 → ℝ)
              (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
            IsGaussianState ρ μ S →
            (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) :=
  ⟨verified_lower_bound, nonadaptive_one_mode_upper⟩
end
