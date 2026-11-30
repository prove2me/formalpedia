-- Prove2me | Theorems.hex_07.hex_55.Thm_GlobalTheory_SiegTwo_form_step
-- name    : GlobalTheory.SiegTwo.form_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:58.251392+00:00
-- url     : https://prove2.me/theorems/07558c03-ac52-57e8-aa59-d61ca047e4f3
-- title:
--   Sieg Two: form step
-- statement:
--   The Sieg Two construction uses the form step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsupp.lean#L363-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsupp.lean#L363-L376

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}

theorem GlobalTheory.SiegTwo.form_step (hM : 0 < M) (hv : ‖v‖ = 1) {j B : ℤ} (h0 : B ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Th (z ^ M) (z ^ (B + M) * v ^ j) = -1 * z ^ (-B) * v ^ (-j) * Th (z ^ M) (z ^ B * v ^ j) ∧
      E (z ^ M) (z ^ (B + M) * v ^ j) = E (z ^ M) (z ^ B * v ^ j) - 1 := by sorry
