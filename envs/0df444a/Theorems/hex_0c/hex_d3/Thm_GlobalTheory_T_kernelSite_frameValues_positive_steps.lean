-- Prove2me | Theorems.hex_0c.hex_d3.Thm_GlobalTheory_T_kernelSite_frameValues_positive_steps
-- name    : GlobalTheory.T.kernelSite_frameValues_positive_steps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:14:53.07458+00:00
-- url     : https://prove2.me/theorems/0cd35aee-863a-5128-b35c-d8965aac9ade
-- title:
--   T: kernel Site frame Values positive steps
-- statement:
--   The T construction uses the kernel Site frame Values positive steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesPositiveStepsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesPositiveStepsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_61.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesPositiveSteps
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_1a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesPositiveStepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelSite_frameValues_positive_steps : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair → S.Pos → S.Law → ∀ j, 1 ≤ j → j < D.R.m → S.Del j) := by sorry
