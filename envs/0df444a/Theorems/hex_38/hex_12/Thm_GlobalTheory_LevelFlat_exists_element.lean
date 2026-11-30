-- Prove2me | Theorems.hex_38.hex_12.Thm_GlobalTheory_LevelFlat_exists_element
-- name    : GlobalTheory.LevelFlat.exists_element
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:52:39.353704+00:00
-- url     : https://prove2.me/theorems/38125aa3-2af7-520c-86f7-2090209ed220
-- title:
--   Level Flat: exists element
-- statement:
--   The Level Flat construction uses the exists element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFaithfullyFlatFullLinearLevelStructure.lean#L56-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFaithfullyFlatFullLinearLevelStructure.lean#L56-L94

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_87.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsIdempotentElemRangeSpMapSubset
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFlatUniversalTorsionTuple
import Definitions.hex_a8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatFullLinearLevelStructure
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.LevelFlat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LevelFlat.exists_element (hL : Laws) {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (B : Type) [CommRing B]
    (x0 : Sp B ⟶ Xo.X) (k : ℕ) (hk : 0 < k) (I I' : Type) [Fintype I] [Fintype I']
    (a b : I → (ptO Xo x0 ⟶ Xo.univ.t.G)) (c d : I' → (ptO Xo x0 ⟶ Xo.univ.t.G))
    (ha : ∀ i, a i ^ k = 1) (hb : ∀ i, b i ^ k = 1) (hc : ∀ i, c i ^ k = 1) (hd : ∀ i, d i ^ k = 1) :
    ∃ e : B, (∀ (T : Type) [CommRing T] (χ : B →+* T), IsUnit (χ e) →
        (∀ i, spMap χ ≫ (a i).left = spMap χ ≫ (b i).left) ∧
          (Nontrivial T → ∀ j, spMap χ ≫ (c j).left ≠ spMap χ ≫ (d j).left)) ∧
      ∀ (K : Type) [Field K] (χ : B →+* K), (∀ i, spMap χ ≫ (a i).left = spMap χ ≫ (b i).left) →
        (∀ j, spMap χ ≫ (c j).left ≠ spMap χ ≫ (d j).left) → IsUnit (χ e) := by sorry
