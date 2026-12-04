-- Prove2me | Theorems.hex_03.hex_3c.Thm_GlobalTheory_KerStd_HypCoord_val_add_two_mod_two
-- name    : GlobalTheory.KerStd.HypCoord.val_add_two_mod_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:02:24.956197+00:00
-- url     : https://prove2.me/theorems/033cc228-3fcb-51c5-a3e5-927bcfb69b12
-- title:
--   Hyp Coord: val add two mod two
-- statement:
--   The Hyp Coord construction uses the val add two mod two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIntegralSigmaSqFixed.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIntegralSigmaSqFixed.lean#L21-L25

import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_c3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixed
import Theorems.hex_66.hex_d0.Thm_Formalism_InvariantFactorPaths_G7_TwoS_val_add_two_mod_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord

theorem GlobalTheory.KerStd.HypCoord.val_add_two_mod_two (D : D7) (p : ℕ) (hO : OrbitPlaces.OrbOK D p) (t : ZMod (nP D p)) :
    (t + 2).val % 2 = t.val % 2 := by sorry
