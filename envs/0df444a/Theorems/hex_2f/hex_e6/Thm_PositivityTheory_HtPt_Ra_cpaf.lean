-- Prove2me | Theorems.hex_2f.hex_e6.Thm_PositivityTheory_HtPt_Ra_cpaf
-- name    : PositivityTheory.HtPt.Ra.cpaf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:09.943795+00:00
-- url     : https://prove2.me/theorems/2fe65015-b72e-4f1f-b0b7-154f0a8fe232
-- title:
--   Ra: cpaf
-- statement:
--   The Ra construction uses the cpaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L55-L78

import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Definitions.hex_56.hex_b6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCpaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra

theorem PositivityTheory.HtPt.Ra.cpaf : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ μ : N →+ ZMod p, ∃ g ∈ afFun p AA.carrier, ∃ ε : R, v (algebraMap R C ε) ^ (p - 1) = v (p : C) ∧ g 0 = 0 ∧ ∀ x, g x - algebraMap R C ε * ((μ x).val : C) ∈ pInt (C := C) R p ∧ v (g x - algebraMap R C ε * ((μ x).val : C)) < v (algebraMap R C ε) := by sorry
