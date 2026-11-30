-- Prove2me | Theorems.hex_0c.hex_48.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_usc_19f9214c712a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_usc_19f9214c712a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:44:15.996375+00:00
-- url     : https://prove2.me/theorems/0c486beb-8b36-5668-a525-442267153c5e
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Psh Local usc 19f9214c712a: P2 M Ground Theory Heights  Heights Nine Statements Psh Local usc 19f9214c712a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Psh Local usc 19f9214c712a construction uses the P2 M Ground Theory Heights  Heights Nine Statements Psh Local usc 19f9214c712a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L17-L24

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_usc_19f9214c712a
    (hloc : ∀ p ∈ U, ∃ W : Set (Fin D → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsPsh W φ) :
    UpperSemicontinuousOn φ U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«PshLocal».«usc» := P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_usc_19f9214c712a
