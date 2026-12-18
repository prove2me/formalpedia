-- Prove2me | Theorems.hex_0a.hex_58.Thm_GlobalTheory_TwV_StepZero_del_zero
-- name    : GlobalTheory.TwV.StepZero.del_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:11:21.473956+00:00
-- url     : https://prove2.me/theorems/0a58a78c-5ea5-5569-a11d-283391c8ca4e
-- title:
--   Step Zero: del zero
-- statement:
--   The Step Zero construction uses the del zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesStepZero.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesStepZero.lean#L10-L13

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_f8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesAllStepsLtMStatement
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesStepZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.StepZero

theorem GlobalTheory.TwV.StepZero.del_zero : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → S.Pair → S.Pos → S.Law → S.Del 0) := by sorry
