-- Prove2me | Theorems.hex_14.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_mul_6beb8eb04f03
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_mul_6beb8eb04f03
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:33.965739+00:00
-- url     : https://prove2.me/theorems/1481e8ad-ceca-5e87-9bd4-a8f0e83a6759
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map mul 6beb8eb04f03: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map mul 6beb8eb04f03
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map mul 6beb8eb04f03 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map mul 6beb8eb04f03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L48-L50

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_mul_6beb8eb04f03 (hVW : V ≤ W) (x y : MRingOver S ι ⧸ V) :
    quotMap hVW (x * y) = quotMap hVW x * quotMap hVW y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«quotMap_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_mul_6beb8eb04f03
