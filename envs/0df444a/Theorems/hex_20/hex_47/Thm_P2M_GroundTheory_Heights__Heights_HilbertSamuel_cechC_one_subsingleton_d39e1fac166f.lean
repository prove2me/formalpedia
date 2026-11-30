-- Prove2me | Theorems.hex_20.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:44.010805+00:00
-- url     : https://prove2.me/theorems/2047fd91-3670-54cf-b264-aad0d8b985a8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel cech C one subsingleton d39e1fac166f: P2 M Ground Theory Heights  Heights Hilbert Samuel cech C one subsingleton d39e1fac166f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel cech C one subsingleton d39e1fac166f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel cech C one subsingleton d39e1fac166f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftModel.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftModel.lean#L34-L36

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f (S : Type) [CommRing S] (M : Type) [AddCommGroup M]
    [Module (MRingOver S PtIdx) M] : Subsingleton (KH.CechC S PtIdx M (0 + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«cechC_one_subsingleton» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechC_one_subsingleton_d39e1fac166f
