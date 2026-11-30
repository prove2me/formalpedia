-- Prove2me | solution 1 for GlobalTheory.SiegQ.ep_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:49:16.394256+00:00
-- url     : https://prove2.me/submissions/ebdb73c3-6b5c-4926-8af8-7f57a804b465

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_SiegQ_lin_ne_zero
import Theorems.hex_da.hex_79.Thm_GlobalTheory_Sieg_Model_hasProd_geom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution {M : ℕ} (hM : 0 < M) {w : ℂ} (hw : ‖w‖ ≤ 1) {e : ℕ}
    (he : 0 < e) {z : ℂ}
    (hz : ‖z‖ < 1) : _root_.GlobalTheory.SiegQ.ep M w e z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h : ∀ m : ℕ, (1 : ℂ) - w * 0 ^ (e + m * M) = 1 := fun m => by
      simp [zero_pow (by omega : e + m * M ≠ 0)]
    simp only [_root_.GlobalTheory.SiegQ.ep, h, tprod_one]
    exact one_ne_zero
  have hq : z ^ M ≠ 0 := pow_ne_zero _ hz0
  have hfac : ∀ m : ℕ, (z ^ M) ^ (m + 1) * (w * z ^ e * (z ^ M)⁻¹) = w * z ^ (e + m * M) := by
    intro m
    rw [pow_succ, pow_add, mul_comm m M, pow_mul]
    field_simp
  have hqn : ‖z ^ M‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hM.ne'
  obtain ⟨P, hP, hprod⟩ := _root_.GlobalTheory.Sieg.Model.hasProd_geom hqn (w * z ^ e * (z ^ M)⁻¹)
    (fun m => by rw [hfac]; exact _root_.GlobalTheory.SiegQ.lin_ne_zero hw (by omega) hz)
  simp only [hfac] at hprod
  rw [_root_.GlobalTheory.SiegQ.ep, hprod.tprod_eq]
  exact hP
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
