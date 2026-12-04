-- Prove2me | Theorems.hex_0d.hex_d6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sg_embA
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.sg_embA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:42.120809+00:00
-- url     : https://prove2.me/theorems/0dd6514e-d6eb-5e6b-b6fb-0236a34540a4
-- title:
--   Cayley Transform Darboux: sg emb A
-- statement:
--   The Cayley Transform Darboux construction uses the sg emb A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/EmbeddingTransposeVectorZero.lean#L106-L106

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix sameBlock posC)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.sg_embA (R S : ℕ) (b) : sg ((embA R S).e b) = sg b := by sorry
