-- Prove2me | Theorems.hex_25.hex_c9.Thm_GlobalTheory_DetCondCheck_ne_neg
-- name    : GlobalTheory.DetCondCheck.ne_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:08.158139+00:00
-- url     : https://prove2.me/theorems/25c9a57a-c1ec-5940-9e89-e92492f0ed70
-- title:
--   Det Cond Check: ne neg
-- statement:
--   The Det Cond Check construction uses the ne neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L31-L36

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.DetCondCheck.ne_neg (H : Host E) {k : Type} [Field k] [CharZero k] {ρ : k}
    (hρ : ρ ^ 2 = -(H.d : k)) : ρ ≠ -ρ := by sorry
