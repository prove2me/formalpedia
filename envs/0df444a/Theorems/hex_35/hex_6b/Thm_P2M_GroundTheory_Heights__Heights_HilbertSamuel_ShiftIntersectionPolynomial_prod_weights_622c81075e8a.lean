-- Prove2me | Theorems.hex_35.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftIntersectionPolynomial_prod_weights_622c81075e8a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftIntersectionPolynomial_prod_weights_622c81075e8a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:39.739774+00:00
-- url     : https://prove2.me/theorems/356b94e4-8372-579d-b22a-2f673f3cc70a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Intersection Polynomial prod weights 622c81075e8a: P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Intersection Polynomial prod weight
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Intersection Polynomial prod weights 622c81075e8a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Intersection Polynomial prod weights 622c81075e8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftIntersectionPolynomial.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftIntersectionPolynomial.lean#L15-L20

import Mathlib
import Definitions.hex_c1.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
import Definitions.hex_e0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombLimit
import Definitions.hex_bb.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftIntersectionPolynomial
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86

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
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply)
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ShiftIntersectionPolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftIntersectionPolynomial_prod_weights_622c81075e8a {n : ℕ} (q : ℝ) (s : Fin n → Fin 2) :
    ∏ j, (![q, 1] : Fin 2 → ℝ) (s j) = q ^ (Finset.univ.filter fun j => s j = 0).card := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftIntersectionPolynomial».«prod_weights» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftIntersectionPolynomial_prod_weights_622c81075e8a
