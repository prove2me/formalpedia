-- Prove2me | Theorems.hex_46.hex_47.Thm_GlobalTheory_Hk3_Smith_exists_diag
-- name    : GlobalTheory.Hk3.Smith.exists_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:40:48.969478+00:00
-- url     : https://prove2.me/theorems/46478c9c-71b7-5d30-91b3-3d8c40015e55
-- title:
--   Smith: exists diag
-- statement:
--   The Smith construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L152-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L152-L204

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.Smith.exists_diag : ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) L),
    ∃ (P : Matrix (Fin m) (Fin m) L) (Q : Matrix (Fin n) (Fin n) L),
      IsUnimod P ∧ IsUnimod Q ∧ IsDiagF (P * x * Q) := by sorry
