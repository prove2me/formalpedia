-- Prove2me | Theorems.hex_2d.hex_43.Thm_PositivityTheory_HtPt_Mi_flat_of_forall
-- name    : PositivityTheory.HtPt.Mi.flat_of_forall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:51:29.066352+00:00
-- url     : https://prove2.me/theorems/2d43108e-92c1-53c7-8b80-28c4b6e87a16
-- title:
--   Mi: flat of forall
-- statement:
--   The Mi construction uses the flat of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MiOpen.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MiOpen.lean#L8-L14

import Mathlib
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_f3.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MiOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mi

theorem PositivityTheory.HtPt.Mi.flat_of_forall {X Z : Scheme.{0}} (f : X ⟶ Z)
    (h : ∀ x : X, ∃ (W : Scheme.{0}) (g : W ⟶ X) (w : W), g w = x ∧ Flat g ∧ Flat (g ≫ f)) : Flat f := by sorry
