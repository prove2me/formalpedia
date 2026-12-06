-- Prove2me | Theorems.hex_21.hex_9f.Thm_GlobalTheory_ThetaTraceBC_reps_iff
-- name    : GlobalTheory.ThetaTraceBC.reps_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:44:43.592305+00:00
-- url     : https://prove2.me/theorems/219f7116-312d-5bfa-a41c-22daedf0b312
-- title:
--   Theta Trace BC: reps iff
-- statement:
--   The Theta Trace BC construction uses the reps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaTraceBaseChangeIff.lean#L29-L37

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC

theorem GlobalTheory.ThetaTraceBC.reps_iff {G G' : Type} [Group G] [Group G'] (u : G →* G') (hu : Function.Injective u) {C : Subgroup G}
    {C' : Subgroup G'} (h₁ : ∀ c, u c ∈ C' ↔ c ∈ C) (h₂ : ∀ c' ∈ C', ∃ c, u c = c') (p : ℕ) {n : ℕ} (r : Fin n → G) :
    IsRepsModTors C' p (fun i => u (r i)) ↔ IsRepsModTors C p r := by sorry
