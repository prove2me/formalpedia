-- Prove2me | solution 1 for GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:17:26.963844+00:00
-- url     : https://prove2.me/submissions/767d1586-1600-4e50-aa0a-8ed3bc613426

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
import Theorems.hex_3c.hex_01.Thm_GlobalTheory_FamilyFourier_Decay_norm_ch
import Theorems.hex_6a.hex_9d.Thm_GlobalTheory_FamilyFourier_Decay_coef_eq_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier GlobalTheory.FamilyFourier.Decay
namespace GlobalTheory.FamilyFourier.Decay
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ) (hU : IsOpen U)
    (hd : DifferentiableOn ℂ h (cov U g))
    (hp : ∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P)
    (b₀ : E) (hb₀ : b₀ ∈ U) (z₀ : Fin g → ℂ) :
    ∃ t ∈ nhds ((b₀, z₀) : Pt E g), ∃ C : ℝ, ∀ n : Fin g → ℤ, ∀ P ∈ t,
      ‖coef h n P.1 * ch n P.2‖ ≤ C * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hb₀)
  have hK : IsCompact (Metric.closedBall b₀ r ×ˢ Metric.closedBall z₀ 3) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKs : Metric.closedBall b₀ r ×ˢ Metric.closedBall z₀ 3 ⊆ cov U g :=
    Set.prod_mono hrU (Set.subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hKs)
  refine ⟨Metric.closedBall b₀ r ×ˢ Metric.closedBall z₀ 1,
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr) (Metric.closedBall_mem_nhds _ one_pos),
    C, ?_⟩
  rintro n ⟨b, z⟩ ⟨hb, hz⟩
  have hbU : b ∈ U := hrU hb
  have hopen : IsOpen (cov U g) := hU.prod isOpen_univ
  have hdb : Differentiable ℂ (fun z => h (b, z)) := fun y => by
    have h1 : DifferentiableAt ℂ h (b, y) :=
      hd.differentiableAt (hopen.mem_nhds ⟨hbU, Set.mem_univ _⟩)
    exact h1.comp y ((differentiableAt_const b).prodMk differentiableAt_id)
  set s : Fin g → ℝ := fun i => (SignType.sign (n i : ℝ) : ℝ) with hs
  set w : Fin g → ℂ := fun i => z i - Complex.I * (s i : ℂ) with hw
  have hs1 : ∀ i, |s i| ≤ 1 := fun i => by
    simp only [hs]
    rcases (SignType.sign (n i : ℝ)) with _ | _ | _ <;> simp
  simp only
  rw [coef_eq_shift h b hdb (fun y i => hp (b, y) ⟨hbU, Set.mem_univ _⟩ i) n w,
    ← integral_mul_const]
  have hvol : (volume : Measure (Fin g → ℝ)).real (Set.Icc 0 1) = 1 := by
    simp [measureReal_def, Real.volume_Icc_pi]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := C * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|))) ?_ ?_).trans (by rw [hvol, mul_one])
  · exact isCompact_Icc.measure_lt_top
  · intro x hx
    have hmem : (fun i => (x i : ℂ)) + w ∈ Metric.closedBall z₀ 3 := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
      intro i
      have h1 : dist (z i) (z₀ i) ≤ 1 := (dist_le_pi_dist z z₀ i).trans hz
      rw [dist_eq_norm] at h1 ⊢
      have h2 : ‖(x i : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
        exact hx.2 i
      have h3 : ‖Complex.I * (s i : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact hs1 i
      have : ((fun i => (x i : ℂ)) + w) i - z₀ i
          = (x i : ℂ) + (z i - z₀ i) - Complex.I * (s i : ℂ) := by
        simp only [hw, Pi.add_apply]; ring
      rw [this]
      have h4 := norm_sub_le ((x i : ℂ) + (z i - z₀ i)) (Complex.I * (s i : ℂ))
      have h5 := norm_add_le (x i : ℂ) (z i - z₀ i)
      linarith
    have hbd := hC (b, (fun i => (x i : ℂ)) + w) ⟨hb, hmem⟩
    rw [mul_assoc, norm_mul, norm_mul, norm_ch, norm_ch, ← Real.exp_add]
    have hexp : -(2 * π * ∑ i, ((-n) i : ℝ) * (((fun i => (x i : ℂ)) + w) i).im)
        + -(2 * π * ∑ i, (n i : ℝ) * (z i).im) = -(2 * π * ∑ i, |(n i : ℝ)|) := by
      rw [← neg_add, ← mul_add, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← self_mul_sign (n i : ℝ)]
      simp [hw, hs]
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
end GlobalTheory.FamilyFourier.Decay
