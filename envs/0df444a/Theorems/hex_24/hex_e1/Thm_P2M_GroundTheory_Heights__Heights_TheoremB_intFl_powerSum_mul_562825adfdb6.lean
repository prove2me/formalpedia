-- Prove2me | Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:31:04.29574+00:00
-- url     : https://prove2.me/theorems/24e1a0fe-eeee-4236-ad98-eddd85c20d79
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B int Fl power Sum mul 562825adfdb6: P2 M Ground Theory Heights  Heights Theorem B int Fl power Sum mul 562825adfdb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B int Fl power Sum mul 562825adfdb6 construction uses the P2 M Ground Theory Heights  Heights Theorem B int Fl power Sum mul 562825adfdb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L15-L18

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6 (hK : RestTerms.FlagIntegralKillsPowerSums.Statement) (d : IndexData)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ d.N) (σ : Fin d.f) (G : XPoly d) :
    intFl d (RestTerms.blockPowerSum d.f d.N k σ * G) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«intFl_powerSum_mul» := P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6
