-- Prove2me | solution 1 for GlobalTheory.UT.ProdConv.powVal_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:07:09.320617+00:00
-- url     : https://prove2.me/submissions/fe57032f-1e8d-408e-89c1-4a2f0bf124fa

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_f2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSubSum
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ProdConv
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {F}
namespace GlobalTheory.UT.ProdConv
theorem _root_.solution {κ : Type} [Fintype κ] {k : ℕ} (c : κ → F) (σ : κ → IntSec U k) (y : (UnifPre.GF (G := G) F).left)
    {i : U.LG.L.ι} (hi : UnifPre.gFK (G := G) F y ∈ U.LG.L.U i) :
    powVal (∑ p, c p • extendSec U F k (genericSec U k (σ p)) : GroupSec U F k) (𝟙 _) y i =
      ∑ p, constVal (groupBase G F) y (c p) * powVal (σ p) (UnifPre.gFK (G := G) F) y i := by
  obtain ⟨J, hJ, e⟩ := exists_good U.LG.L U.LG.isLB y (fun _ : PUnit => UnifPre.gFK (G := G) F) (fun _ => i)
    (fun _ _ _ => rfl) (fun _ => hi)
  obtain rfl : J (UnifPre.gFK (G := G) F) = i := e PUnit.unit
  have e₁ := sval_sum' hJ (𝟙 _) Finset.univ (fun p => (c p • extendSec U F k (genericSec U k (σ p)) : GroupSec U F k))
  refine Eq.trans (congrArg (fun q => powVal _ (𝟙 _) y (J q)) (Category.id_comp _).symm)
    (e₁.trans (Finset.sum_congr rfl fun p _ => ?_))
  have e₂ : sval (extendSec U F k (genericSec U k (σ p))) (𝟙 _) y J = sval (σ p) (UnifPre.gFK (G := G) F) y J :=
    (sval_pullOver _ _ _ (𝟙 _) hJ).trans ((sval_pullOver _ _ (σ p) _ hJ).trans (by rw [Category.id_comp]))
  exact (sval_smul' hJ _ _ _).trans (congrArg₂ (· * ·) (by rw [Category.id_comp])
    (e₂.trans (congrArg (fun q => powVal (σ p) _ y (J q)) (Category.comp_id _))))
end GlobalTheory.UT.ProdConv
