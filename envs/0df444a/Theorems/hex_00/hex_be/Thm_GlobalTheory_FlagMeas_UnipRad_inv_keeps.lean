-- Prove2me | Theorems.hex_00.hex_be.Thm_GlobalTheory_FlagMeas_UnipRad_inv_keeps
-- name    : GlobalTheory.FlagMeas.UnipRad.inv_keeps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:58:06.852816+00:00
-- url     : https://prove2.me/theorems/00beffdf-4a12-4d71-b89a-4d6f64f7e1f4
-- title:
--   Unip Rad: inv keeps
-- statement:
--   The Unip Rad construction uses the inv keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentRadicalClosedSubgroupKeeps.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentRadicalClosedSubgroupKeeps.lean#L17-L30

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.UnipRad
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.FlagMeas.UnipRad.inv_keeps (g : Formalism.REAL.UJ ε) (V : Submodule ℂ (Fin n → ℂ)) (h : ∀ y ∈ V, uMat g *ᵥ y ∈ V) :
    ∀ y ∈ V, uMat g⁻¹ *ᵥ y ∈ V := by sorry
