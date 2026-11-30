-- Prove2me | Theorems.hex_12.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:19.316375+00:00
-- url     : https://prove2.me/theorems/1234d414-2312-5acb-aad7-ba6b4879c9ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms exists form of charts 44cf060c9a32: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms exists form of chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms exists form of charts 44cf060c9a32 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms exists form of charts 44cf060c9a32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L129-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L129-L192

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32 {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (j : Fin (D + 1)) (d : ℕ) (x : Ω)
    (hx : ∀ k, x * (l j / l k) ^ d ∈ Algebra.adjoin ℚ (Set.range fun i => l i / l k)) :
    ∃ c : MvPolynomial (Fin (D + 1)) ℚ, c.IsHomogeneous d ∧ aeval (fun i => l i / l j) c = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«exists_form_of_charts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32
