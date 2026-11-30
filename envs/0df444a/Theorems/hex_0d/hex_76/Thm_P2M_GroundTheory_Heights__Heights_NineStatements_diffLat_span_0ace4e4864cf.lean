-- Prove2me | Theorems.hex_0d.hex_76.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_span_0ace4e4864cf
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_span_0ace4e4864cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:44.66225+00:00
-- url     : https://prove2.me/theorems/0d7661ac-1b04-5ccb-a132-94518f25f3a0
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements diff Lat span 0ace4e4864cf: P2 M Ground Theory Heights  Heights Nine Statements diff Lat span 0ace4e4864cf
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements diff Lat span 0ace4e4864cf construction uses the P2 M Ground Theory Heights  Heights Nine Statements diff Lat span 0ace4e4864cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L80-L104

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N ρ : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_span_0ace4e4864cf (s : Em →+* K) (w : Fin ρ → Fin N → Em) :
    diffLat s (Submodule.span (𝓞 Em) (Set.range w)) = idealLat (fun a i => s (w a i)) (extDifferent s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«diffLat_span» := P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_span_0ace4e4864cf
