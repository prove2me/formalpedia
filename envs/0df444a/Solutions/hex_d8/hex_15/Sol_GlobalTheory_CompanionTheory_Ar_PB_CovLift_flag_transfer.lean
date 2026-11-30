-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovLift.flag_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:03:31.862232+00:00
-- url     : https://prove2.me/submissions/55464b2e-7bf6-414b-b05c-0c2aef215a10

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovLift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.CovLift
theorem _root_.solution (N j : ℕ) (i : Fin N) (hj : j ≤ N) {κ κ' : Type} [Fintype κ] [Fintype κ']
    (u : κ → Finset (Fin N) → ℂ) (u' : Finset (Fin N) → κ → ℂ) (uu : κ' → Finset (Fin N) → ℂ)
    (A T h : Matrix (Fin N) (Fin N) ℂ) (a a' : ℂ) (z₀ : κ → ℂ) (z₁ : κ' → ℂ)
    (hu : ∀ I I', IsStepRows N j i I → IsStepRows N j i I' → ∑ m, u' I m * u m I' = if I = I' then 1 else 0)
    (hA : A * T = 1) (hTh : IsBlockDiag j (T * h)) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h0 : ∀ m, z₀ m = a * ∑ I, u m I * minorIJ (T * h) I (stepCols N j i))
    (h1 : ∀ m, z₁ m = a' * ∑ I, uu m I * minorIJ h I (stepCols N j i)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ m, z₁ m = c * ∑ I, uu m I * ∑ I', if IsStepRows N j i I' then
      minorIJ A I I' * ∑ m', u' I' m' * z₀ m' else 0 := by
  obtain ⟨hCB, hvan', -, -⟩ := GlobalTheory.T.block_diagonal_minor_vanishing ℂ N j i hj
  have hvan : ∀ I, ¬ IsStepRows N j i I → minorIJ (T * h) I (stepCols N j i) = 0 := fun I hI => by
    rcases hvan' (T * h) I hTh hI with e | e
    · exact e
    · refine dif_neg fun hc => hI ⟨hc, ?_⟩
      rw [e, Finset.card_empty, Finset.card_eq_zero] at hc
      rw [hc]
      exact Finset.empty_subset _
  have step : ∀ I', IsStepRows N j i I' → ∑ m', u' I' m' * z₀ m' = a * minorIJ (T * h) I' (stepCols N j i) := by
    intro I' hI'
    calc ∑ m', u' I' m' * z₀ m'
        = a * ∑ I, (∑ m', u' I' m' * u m' I) * minorIJ (T * h) I (stepCols N j i) := by
          simp only [h0, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun m _ => by ring
      _ = a * minorIJ (T * h) I' (stepCols N j i) := by
          congr 1
          rw [Finset.sum_eq_single I']
          · rw [hu I' I' hI' hI', if_pos rfl, one_mul]
          · intro I _ hne
            by_cases hI : IsStepRows N j i I
            · rw [hu I' I hI' hI, if_neg hne.symm, zero_mul]
            · rw [hvan I hI, mul_zero]
          · simp
  have hmin : ∀ I, minorIJ h I (stepCols N j i) = a⁻¹ * ∑ I', if IsStepRows N j i I' then
      minorIJ A I I' * ∑ m', u' I' m' * z₀ m' else 0 := by
    intro I
    have e : h = A * (T * h) := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    conv_lhs => rw [e]
    rw [hCB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => ?_
    by_cases hI' : IsStepRows N j i I'
    · rw [if_pos hI', step I' hI']
      field_simp
    · rw [if_neg hI', hvan I' hI', mul_zero, mul_zero]
  refine ⟨a' * a⁻¹, mul_ne_zero ha' (inv_ne_zero ha), fun m => ?_⟩
  rw [h1 m, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hmin I]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.CovLift
