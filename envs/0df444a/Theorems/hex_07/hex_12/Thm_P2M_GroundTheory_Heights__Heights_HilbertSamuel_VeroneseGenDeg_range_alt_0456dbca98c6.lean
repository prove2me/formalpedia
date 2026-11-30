-- Prove2me | Theorems.hex_07.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:33.448261+00:00
-- url     : https://prove2.me/theorems/071239ef-87fb-5f22-a5ae-c024c9700349
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg range alt 0456dbca98c6: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg range alt 0456dbca98c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg range alt 0456dbca98c6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg range alt 0456dbca98c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L27-L36

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6 (D : ℕ) : Set.range (Veronese.x D) = Set.range (Veronese.t D) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«range_alt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6
