-- Prove2me | Theorems.hex_04.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_apply_6b4953f0a8b3
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_intFl_apply_6b4953f0a8b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:24:54.814625+00:00
-- url     : https://prove2.me/theorems/043f21d5-0b6b-461b-a571-b90b7a7692df
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B int Fl apply 6b4953f0a8b3: P2 M Ground Theory Heights  Heights Theorem B int Fl apply 6b4953f0a8b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B int Fl apply 6b4953f0a8b3 construction uses the P2 M Ground Theory Heights  Heights Theorem B int Fl apply 6b4953f0a8b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L12-L13

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_intFl_apply_6b4953f0a8b3 (d : IndexData) (G : XPoly d) :
    intFl d G = flagNormalisation d.f d.N * RestTerms.flagIntegral d.f d.N G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«intFl_apply» := P2M_GroundTheory_Heights__Heights_TheoremB_intFl_apply_6b4953f0a8b3
