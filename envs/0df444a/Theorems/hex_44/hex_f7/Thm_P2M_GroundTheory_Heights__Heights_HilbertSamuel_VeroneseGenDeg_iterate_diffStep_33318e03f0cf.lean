-- Prove2me | Theorems.hex_44.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_iterate_diffStep_33318e03f0cf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_iterate_diffStep_33318e03f0cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:36.69628+00:00
-- url     : https://prove2.me/theorems/44f75b0d-2317-5f1d-9b8f-cde6560a1e24
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg iterate diff Step 33318e03f0cf: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg iterate diff Step 33318e03f0cf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg iterate diff Step 33318e03f0cf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg iterate diff Step 33318e03f0cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L69-L83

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_iterate_diffStep_33318e03f0cf (D : ℕ) (H : (Unit → ℤ) → ℤ) (k : ℤ) :
    (GroundTheory.Heights₂.Heights.NumbersDVR.diffStep 1)^[D] H (fun _ => k) =
      (fwdDiff (1 : ℤ))^[D] (fun j : ℤ => H (fun _ => j)) (k - D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«iterate_diffStep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_iterate_diffStep_33318e03f0cf
