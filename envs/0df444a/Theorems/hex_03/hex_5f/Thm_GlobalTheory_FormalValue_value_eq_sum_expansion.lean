-- Prove2me | Theorems.hex_03.hex_5f.Thm_GlobalTheory_FormalValue_value_eq_sum_expansion
-- name    : GlobalTheory.FormalValue.value_eq_sum_expansion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:45:48.907848+00:00
-- url     : https://prove2.me/theorems/035f6fb4-df36-54e1-b628-dc2e2bf7a66f
-- title:
--   Formal Value: value eq sum expansion
-- statement:
--   The Formal Value construction uses the value eq sum expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GermEqZeroOfThickenings.lean#L669-L701
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GermEqZeroOfThickenings.lean#L669-L701

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue

theorem GlobalTheory.FormalValue.value_eq_sum_expansion {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (hR : AdmBase R I)
    {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : Unif I D A G)
    {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S] [IsAdicComplete (I.map (algebraMap R S)) S]
    (g : GtPt D.toPre (Over.mk (spMap (algebraMap R S)))) (x : Sp S ⟶ G.left)
    (hx : IsFormalPt U.toUnifPre (I.map (algebraMap R S)) g x) :
    (∀ jL jM, ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM →
      (∀ τ : S, IsTau U.toUnifPre (I.map (algebraMap R S)) x jL jM τ ↔
        τ = tau U.toUnifPre (I.map (algebraMap R S)) x jL jM) ∧
      (∀ jL' jM', ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL' → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM' →
        (tau U.toUnifPre (I.map (algebraMap R S)) x jL jM).val * valR (basePt g) _ (D.toPre.P.L.g jM jM').val =
          valR x _ (U.LG.L.g jL jL').val * (tau U.toUnifPre (I.map (algebraMap R S)) x jL' jM').val) ∧
      ∀ α, ∃ jf jt, CohCharts g α jM jf jt) ∧
    ∀ (k : ℕ) (σ : H0 U.LG.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α), (∀ e, U.ExpandsAt e k σ f) →
      (∀ e, ∃ F : Finset D.toPre.X,
        (∀ α ∉ F, ∀ jf, ⊤ ≤ basePt g ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) jf →
          famVal g (f α) jf ∈ I.map (algebraMap R S) ^ (e + 1)) ∧
        ∀ (F' : Finset D.toPre.X) (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) (jf jt : D.toPre.X → Fin 4 → D.toPre.P.L.ι),
          F ⊆ F' → ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM →
          (∀ α ∈ F', CohCharts g α jM (jf α) (jt α)) →
          secVal U.toUnifPre σ x jL - (tau U.toUnifPre (I.map (algebraMap R S)) x jL jM).val ^ k *
            ∑ α ∈ F', famVal g (f α) (jf α) * coordVal g α (jt α) ∈ I.map (algebraMap R S) ^ (e + 1)) ∧
      ∀ f' : ∀ α : D.toPre.X, D.toPre.SecB k α, (∀ e, U.ExpandsAt e k σ f') → f = f' := by sorry
