-- Prove2me | Theorems.hex_23.hex_17.Thm_GlobalTheory_LocalUnit_fg_ker
-- name    : GlobalTheory.LocalUnit.fg_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:30.040604+00:00
-- url     : https://prove2.me/theorems/23175461-2caf-5c83-a08b-183027b3a0c5
-- title:
--   Local Unit: fg ker
-- statement:
--   The Local Unit construction uses the fg ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L160-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L160-L185

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_83.hex_45.Thm_GlobalTheory_Retract_fg_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]

theorem GlobalTheory.LocalUnit.fg_ker [Module.Finite O B] (ψ : B →ₐ[O] O) : (RingHom.ker ψ).FG := by sorry
