-- Prove2me | Theorems.hex_1e.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_fwdDiff_hilbPoly_910526d6c41f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_fwdDiff_hilbPoly_910526d6c41f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:12.251185+00:00
-- url     : https://prove2.me/theorems/1e95dd49-86c7-5bb3-a844-95b9579880cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg fwd Diff hilb Poly 910526d6c41f: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg fwd Diff hilb Poly 910526d6c41f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg fwd Diff hilb Poly 910526d6c41f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg fwd Diff hilb Poly 910526d6c41f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L95-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L95-L108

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_fwdDiff_hilbPoly_910526d6c41f (D : ℕ) (y : ℚ) : (fwdDiff (1 : ℚ))^[D] (hilbPoly D).eval y = 2 ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«fwdDiff_hilbPoly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_fwdDiff_hilbPoly_910526d6c41f
