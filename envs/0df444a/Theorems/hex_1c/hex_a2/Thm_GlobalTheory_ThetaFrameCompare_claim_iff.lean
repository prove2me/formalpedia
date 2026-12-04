-- Prove2me | Theorems.hex_1c.hex_a2.Thm_GlobalTheory_ThetaFrameCompare_claim_iff
-- name    : GlobalTheory.ThetaFrameCompare.claim_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:00.173874+00:00
-- url     : https://prove2.me/theorems/1ca21f3e-6c23-5af6-b570-b847fd26c898
-- title:
--   Theta Frame Compare: claim iff
-- statement:
--   The Theta Frame Compare construction uses the claim iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L216-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L216-L219

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback

theorem GlobalTheory.ThetaFrameCompare.claim_iff : Claim ↔ (ThetaFrameAll ∧ GenFibreAll) ∧ FibreGenerator := by sorry
