-- Prove2me | Theorems.hex_40.hex_ad.Thm_GlobalTheory_T_exists_frame_conj_unitaryBlock_eq_unitaryComplement
-- name    : GlobalTheory.T.exists_frame_conj_unitaryBlock_eq_unitaryComplement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:29:11.730358+00:00
-- url     : https://prove2.me/theorems/40ad9d8c-bd5b-5eba-a0d2-a7d96d46e7f6
-- title:
--   T: exists frame conj unitary Block eq unitary Complement
-- statement:
--   The T construction uses the exists frame conj unitary Block eq unitary Complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFrameConjUnitaryBlockEqUnitaryComplementStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFrameConjUnitaryBlockEqUnitaryComplementStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_frame_conj_unitaryBlock_eq_unitaryComplement : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → ∃ g, PI.UpqRep.IsFrameW k r z g ∧ (∀ x ∈ PI.UpqRep.UJset (PI.UpqRep.allPos k), g * PI.UpqRep.blockW k r x * g⁻¹ ∈ Formalism.QuantumDeterminants.UWset k r z) ∧ ∀ y ∈ Formalism.QuantumDeterminants.UWset k r z, ∃ x ∈ PI.UpqRep.UJset (PI.UpqRep.allPos k), y = g * PI.UpqRep.blockW k r x * g⁻¹ := by sorry
