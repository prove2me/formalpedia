-- Prove2me | solution 1 for GlobalTheory.FracBd.shift_hasQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:05.151171+00:00
-- url     : https://prove2.me/submissions/a06ecb0d-0b71-4490-8c43-db4cacae9175

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
open GlobalTheory.QFam
namespace GlobalTheory.FracBd
theorem _root_.solution {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} (h : HasQ N f a) (d : ℕ) :
    HasQ N (fun τ => f τ * ee ((d : ℂ) / N * (τ : ℂ))) (fun n => if d ≤ n then a (n - d) else 0) := by
  intro τ
  have h1 := (h τ).mul_right (ee ((d : ℂ) / N * (τ : ℂ)))
  rw [← hasSum_nat_add_iff' d]
  have hz : ∑ i ∈ Finset.range d, (if d ≤ i then a (i - d) else 0) *
      Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * τ / N) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  rw [hz, sub_zero]
  convert h1 using 2 with n
  case e'_5 =>
    simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel, ee]
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  all_goals rfl
end GlobalTheory.FracBd
