-- Prove2me | Theorems.hex_17.hex_88.Thm_GlobalTheory_HoweR_SecondQuad_raiB_comm
-- name    : GlobalTheory.HoweR.SecondQuad.raiB_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:53:26.466051+00:00
-- url     : https://prove2.me/theorems/1788ee9e-ce09-50dd-9c01-e1524b1a650d
-- title:
--   Second Quad: rai B comm
-- statement:
--   The Second Quad construction uses the rai B comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSecondActionQuadraticIdentityModCoinvariants.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSecondActionQuadraticIdentityModCoinvariants.lean#L70-L76

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.SecondQuad
variable {P Q R S : ℕ}

theorem GlobalTheory.HoweR.SecondQuad.raiB_comm (l m : Ln P Q R S) : raiB l * raiB m = raiB m * raiB l := by sorry
