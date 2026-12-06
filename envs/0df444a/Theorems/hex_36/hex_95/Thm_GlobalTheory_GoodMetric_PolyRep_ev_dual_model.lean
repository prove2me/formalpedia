-- Prove2me | Theorems.hex_36.hex_95.Thm_GlobalTheory_GoodMetric_PolyRep_ev_dual_model
-- name    : GlobalTheory.GoodMetric.PolyRep.ev_dual_model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:45:57.072139+00:00
-- url     : https://prove2.me/theorems/36956543-f02c-59c9-b4c2-f56707123f59
-- title:
--   Poly Rep: ev dual model
-- statement:
--   The Poly Rep construction uses the ev dual model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L94-L104

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PolyRep
variable {ι : Type} {m : ι → ℕ}
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
variable {ι : Type} {m : ι → ℕ}

theorem GlobalTheory.GoodMetric.PolyRep.ev_dual_model [Fintype ι] (ρ : _root_.GlobalTheory.GoodMetric.PolyRep m) {R : Type} [CommRing R] (A : _root_.GlobalTheory.FlagBundle.Mat m R) (i j : Fin ρ.M) :
    ρ.ev (R := DualNumber R) (fun τ => Matrix.of fun a b =>
        TrivSqZeroExt.inl ((1 : _root_.GlobalTheory.FlagBundle.Mat m R) τ a b) + TrivSqZeroExt.inr (A τ a b)) i j
      = TrivSqZeroExt.inl ((1 : Matrix (Fin ρ.M) (Fin ρ.M) R) i j) + TrivSqZeroExt.inr (ρ.lie A i j) := by sorry
