-- Prove2me | solution 1 for GlobalTheory.QuotTower.mulP_faithfullyFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:21:26.00337+00:00
-- url     : https://prove2.me/submissions/4cfc363e-56a2-4781-b8e8-1f625f04b052

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPFlat
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_34.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPNFaithfullyFlat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_82.hex_dc.Thm_GlobalTheory_PDivGroup_Test_mulP_injective
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_PDivGroup_mulP_flat
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuotTower
open scoped TensorProduct
variable {p : ℕ} {R : Type} [CommRing R]
variable {G H : PDivGroup p R} {A : Over (Sp R)} [GrpObj A]
namespace GlobalTheory.QuotTower
theorem _root_.solution (G : PDivGroup p R) (n : ℕ) :
    ((G.mulP n : G.A n →ₐ[R] G.A (n + 1)) : G.A n →+* G.A (n + 1)).FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨mulP_flat p R G n, fun P => ?_⟩
  letI : Algebra (G.A n) (G.A (n + 1)) :=
    ((G.mulP n : G.A n →ₐ[R] G.A (n + 1)) : G.A n →+* G.A (n + 1)).toAlgebra
  haveI : IsScalarTower R (G.A n) (G.A (n + 1)) := IsScalarTower.of_algebraMap_eq fun r =>
    ((G.mulP n : G.A n →ₐ[R] G.A (n + 1)).commutes r).symm
  haveI : Module.Finite (G.A n) (G.A (n + 1)) := Module.Finite.of_restrictScalars_finite R _ _
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := G.A (n + 1)) P.asIdeal ⊥ (by
    rw [← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot (algebraMap (G.A n) (G.A (n + 1)))).1 (Test.mulP_injective G n)]
    exact bot_le)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext e⟩
end GlobalTheory.QuotTower
