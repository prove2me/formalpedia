-- Prove2me | Theorems.hex_30.hex_55.Thm_GlobalTheory_PolTest_linComb_g_eq_one
-- name    : GlobalTheory.PolTest.linComb_g_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:11:13.411792+00:00
-- url     : https://prove2.me/theorems/3055dccb-e231-5613-bb35-1aa4773cbecb
-- title:
--   Pol Test: lin Comb g eq one
-- statement:
--   The Pol Test construction uses the lin Comb g eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/NotRelAmpleOfNotIsProper.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/NotRelAmpleOfNotIsProper.lean#L12-L15

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.Inh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolTest

theorem GlobalTheory.PolTest.linComb_g_eq_one {X Y : Scheme.{0}} {K : Type} [Fintype K] (L : LB X)
    (h : ∀ i j, L.g i j = 1) (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (j j' : (LB.LinComb L φ ε).ι) : (LB.LinComb L φ ε).g j j' = 1 := by sorry
