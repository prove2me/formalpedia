-- Prove2me | solution 1 for GlobalTheory.InsepDescent.torus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:45.137021+00:00
-- url     : https://prove2.me/submissions/34c38907-832f-4744-84ff-5ed9ef4b610f

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_SplitTorus_connectedSpace_of_isLocalRing
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_SplitTorus_torusMap_bcMap
import Theorems.hex_52.hex_5a.Thm_GlobalTheory_SplitTorus_torusMap_id
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_81.hex_96.Thm_GlobalTheory_splitTorus_hom_proper_trivial_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory GlobalTheory.InsepDescent
namespace GlobalTheory.InsepDescent
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {G : Over (Sp R)} [GrpObj G] (Q₁ Q₂ : TQ G X) {S₀ : Scheme.{0}}
    [Nonempty S₀] (δ : S₀ ⟶ Sp R) (h : bcMap δ X ≫ Q₁.i.left = bcMap δ X ≫ Q₂.i.left) : Q₁.i = Q₂.i := by
  have := Q₁.i_hom
  have := Q₂.i_hom
  have := Q₁.q_hom
  have := Q₁.isAb.proper
  have : ConnectedSpace (Sp R) := connectedSpace_of_isLocalRing R
  have h₀ := splitTorus_hom_proper_trivial_local R X Q₁.B (Q₂.i ≫ Q₁.q) inferInstance
  have : Mono (η[Q₁.B]) := ⟨fun a b _ => toUnit_unique a b⟩
  have : Mono Q₁.i := Q₁.isKernel.mono_fst_of_mono
  obtain ⟨e, he, -⟩ := Q₁.isKernel.exists_lift Q₂.i (toUnit _) h₀
  have : IsMonHom e := ⟨by rw [← cancel_mono Q₁.i, Category.assoc, he, IsMonHom.one_hom, IsMonHom.one_hom], by
    rw [← cancel_mono Q₁.i, Category.assoc, he, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, he]⟩
  obtain ⟨φ, rfl⟩ := exists_eq_torusMap e
  rw [← he, Over.comp_left, ← Category.assoc, cancel_mono, ← torusMap_bcMap] at h
  have h₁ : torusMap S₀ φ = torusMap S₀ (AddMonoidHom.id X) := by
    rw [torusMap_id]
    refine Over.OverMorphism.ext ((isPullback_bcMap δ X).hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    rw [← h, Over.id_left, Category.id_comp]
  rw [← he, torusMap_injective h₁, torusMap_id, Category.id_comp]
end GlobalTheory.InsepDescent
