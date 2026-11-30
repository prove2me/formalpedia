-- Prove2me | Theorems.hex_34.hex_7d.Thm_GlobalTheory_MulLawsCompare_res_res
-- name    : GlobalTheory.MulLawsCompare.res_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:01.806904+00:00
-- url     : https://prove2.me/theorems/347dbe10-d23c-40a4-9036-e4d7c6215712
-- title:
--   Mul Laws Compare: res res
-- statement:
--   The Mul Laws Compare construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/NatCastNeZeroOfIsUnit.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/NatCastNeZeroOfIsUnit.lean#L19-L24

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion

theorem GlobalTheory.MulLawsCompare.res_res {X : Scheme.{0}} {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (u : Γ(X, W)ˣ) :
    res h (res h' u) = res (h.trans h') u := by sorry
