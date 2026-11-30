-- Prove2me | Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
-- name    : GlobalTheory.SmoothAutCheck.gram_det_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:54.726687+00:00
-- url     : https://prove2.me/theorems/213bffbc-a040-4bb5-855b-bcf0e1ed0d48
-- title:
--   Smooth Aut Check: gram det ne
-- statement:
--   The Smooth Aut Check construction uses the gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L67-L83

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmoothAutCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.SmoothAutCheck.gram_det_ne : V.gram.det ≠ 0 := by sorry
