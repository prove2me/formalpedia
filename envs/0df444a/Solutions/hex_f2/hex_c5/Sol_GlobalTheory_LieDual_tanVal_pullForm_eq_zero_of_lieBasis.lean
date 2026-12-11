-- Prove2me | solution 1 for GlobalTheory.LieDual.tanVal_pullForm_eq_zero_of_lieBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T05:01:53.179265+00:00
-- url     : https://prove2.me/submissions/a2ddcbf4-7991-4048-b987-f522b575cd04

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_ea.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjectiveStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZeroStatement
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_c4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFormVanishesTangentsOfLieBasis
import Theorems.hex_a4.hex_b2.Thm_GlobalTheory_LieDual_tanVal_pullForm_baseChange
import Theorems.hex_52.hex_29.Thm_GlobalTheory_LieDual_tanVal_list_prod_eq_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_5c.hex_ec.Thm_GlobalTheory_GrpTangent_isTangent_epsScale
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieDual
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.LieDual
theorem _root_.solution : ∀ (R : Type) [CommRing R] (B : Over (Sp R)) [GrpObj B] [IsCommMonObj B], Smooth B.hom → ∀ (n : ℕ) (y : Fin n → (epsR R ⟶ B)), IsLieBasis y → ∀ f : Form (B.hom ≫ 𝟙 (Sp R)), (∀ i, tanVal (y i) f = 0) → ∀ (R' : Type) [CommRing R'] (σ : R →+* R') (B' : Over (Sp R')) [GrpObj B'] [IsCommMonObj B'] (φ : B'.left ⟶ B.left), IsGrpPullback B' B (spMap σ) φ → ∀ (m : IsMor (dp0 R) (B.hom ≫ 𝟙 (Sp R)) (dp0 R') (B'.hom ≫ 𝟙 (Sp R')) σ φ) (v : epsR R' ⟶ B'), IsTangent v → tanVal v (m.pullForm f) = 0 := by
  intro R _ B _ _ hs n y hy f hf R' _ σ B' _ _ φ hφ m v hv
  obtain ⟨y', hy', e⟩ := GlobalTheory.exists_isLieBasis_baseChange R R' σ B B' φ hφ hs n y hy
  have h0 : ∀ i, tanVal (y' i) (m.pullForm f) = 0 := fun i => by
    rw [tanVal_pullForm_baseChange m (e i) f, hf i, map_zero]
  obtain ⟨c, ⟨u, hu, rfl⟩, -⟩ := hy'.2 v hv
  have hu' : ∀ i, u i = GrpTangent.epsScale (c i) ≫ y' i := fun i => Over.OverMorphism.ext (hu i)
  refine (tanVal_list_prod_eq_zero (m.pullForm f) _ fun w hw => ?_).2
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
  rw [hu' i]
  exact ⟨GrpTangent.isTangent_epsScale _ (hy'.1 i), by rw [tanVal_epsScale, h0 i, mul_zero]⟩
end GlobalTheory.LieDual
