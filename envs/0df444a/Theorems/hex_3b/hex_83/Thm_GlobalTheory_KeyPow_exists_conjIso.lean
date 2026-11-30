-- Prove2me | Theorems.hex_3b.hex_83.Thm_GlobalTheory_KeyPow_exists_conjIso
-- name    : GlobalTheory.KeyPow.exists_conjIso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:19:29.962139+00:00
-- url     : https://prove2.me/theorems/3b834aac-c2ae-5a92-8c89-13e54bbca825
-- title:
--   Key Pow: exists conj Iso
-- statement:
--   The Key Pow construction uses the exists conj Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsIsGrpPullbackPow.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsIsGrpPullbackPow.lean#L101-L116

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {X X' Y Y' : Scheme.{0}} {J : Type} [Fintype J] {L : LB X} {L' : LB X'} {φ : X' ⟶ X} {ψ : Y' ⟶ Y}
  {p : J → (Y ⟶ X)} {p' : J → (Y' ⟶ X')}

theorem GlobalTheory.KeyPow.exists_conjIso {B M : LB Y} {B' M' : LB Y'} (hB : B.IsLB) (hM : M.IsLB) (hB' : B'.IsLB) (hM' : M'.IsLB)
    (u : LB.Iso B' (B.pull ψ)) (hu : PGen u) (a : LB.Iso M B) (ha : a.IsGen) (a' : LB.Iso M' B') (ha' : a'.IsGen) :
    ∃ W : LB.Iso M' (M.pull ψ), PGen W ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) c c' b b', ψ (r z) ∈ B.U c →
      r z ∈ B'.U c' → ψ (r z) ∈ M.U b → r z ∈ M'.U b' →
      gv a (r ≫ ψ) z c b * gw W r z b b' = gw u r z c c' * gv a' r z c' b' := by sorry
