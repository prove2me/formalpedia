-- Prove2me | solution 1 for GlobalTheory.GroupExpansionLinear.expandsG_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:24.085262+00:00
-- url     : https://prove2.me/submissions/8e40e1ae-1a90-424f-9b85-da6deccd763d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_66.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExpandsGSum
import Theorems.hex_72.hex_bf.Thm_GlobalTheory_ExpansionLinear_fam_sum_f
import Theorems.hex_9b.hex_d3.Thm_GlobalTheory_ExpansionLinear_scal_mul
import Theorems.hex_ad.hex_64.Thm_GlobalTheory_ExpansionLinear_secLin_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GroupExpansionLinear
open GlobalTheory.ExpansionLinear
namespace GlobalTheory.GroupExpansionLinear
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) (F : Type) [Field F] [Algebra (FractionRing V) F] (k l : ℕ) (c : Fin l → F) (σ : Fin l → U.SecGF F k) (s : Fin l → Fam D.toPre F k) (σ' : U.SecGF F k), (∀ i, U.ExpandsG F k (σ i) (s i)) → (∀ jj, σ'.f jj = ∑ i, resTop _ (scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left (c i)) * (σ i).f jj) → U.ExpandsG F k σ' (∑ i, c i • s i) := by
  intro R _ _ _ _ D A G _ _ U F _ _ k n c σ' s σ₀ ht h₀
  choose m d σ f hexp hG hB using ht
  let e : Fin (Fintype.card (Σ l, Fin (m l))) ≃ Σ l, Fin (m l) := (Fintype.equivFin _).symm
  refine ⟨_, fun i => c (e i).1 * d (e i).1 (e i).2, fun i => σ (e i).1 (e i).2, fun i => f (e i).1 (e i).2,
    fun i => hexp _ _, ?_, fun α => ?_⟩
  · exact secLin_comb _ _ _ _ _ _ _ σ' _ h₀ σ _ hG e _ (fun i => GlobalTheory.ExpansionLinear.scal_mul _ _ _)
  · exact secLin_comb _ _ _ _ _ _ (fun l => scal (fst (TF (R := R) F) D.toPre.P.A).left (c l))
      (fun l => (s l).s α) _ (fun j => fam_sum_f _ _ α j) (fun l i => f l i α) _ (fun l => hB l α) e _
      (fun i => GlobalTheory.ExpansionLinear.scal_mul _ _ _)
end GlobalTheory.GroupExpansionLinear
