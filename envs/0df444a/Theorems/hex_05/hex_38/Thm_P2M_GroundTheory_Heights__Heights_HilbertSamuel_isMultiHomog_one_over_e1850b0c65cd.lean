-- Prove2me | Theorems.hex_05.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_one_over_e1850b0c65cd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_one_over_e1850b0c65cd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:51.983483+00:00
-- url     : https://prove2.me/theorems/053881f5-fead-58de-9a23-15a35251b2d6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog one over e1850b0c65cd: P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog one over e1850b0c65cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog one over e1850b0c65cd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog one over e1850b0c65cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPerturb.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPerturb.lean#L69-L73

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_one_over_e1850b0c65cd (S : Type) [CommRing S] [Nontrivial S] (a : Unit → ℕ) (ha : ∀ k, a k = 0) :
    IsMultiHomog (1 : MRingOver S (GlobalTheory (Fin 2))) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isMultiHomog_one_over» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_one_over_e1850b0c65cd
