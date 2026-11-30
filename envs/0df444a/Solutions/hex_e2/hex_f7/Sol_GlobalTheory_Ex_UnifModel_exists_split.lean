-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:58:09.588669+00:00
-- url     : https://prove2.me/submissions/024b5208-b150-447c-9d0b-dad33eefe437

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_Ex_UnifModel_exists_finite_split
import Theorems.hex_54.hex_fb.Thm_GlobalTheory_Ex_UnifModel_isLocalHom_of_integral
import Theorems.hex_ce.hex_72.Thm_GlobalTheory_Ex_UnifModel_isAlgClosed_of_surjective
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [CharZero V] (F : Type) [Field F] [IsAlgClosed F]
    [Algebra V F] [FaithfulSMul V F] [Algebra.IsAlgebraic V F] (G : Over (Sp V)) [GrpObj G] (hG : IsSemiAbelian G) :
    ∃ (W : Subalgebra V F) (_ : IsDiscreteValuationRing W), IsAdicComplete (IsLocalRing.maximalIdeal W) W ∧
      Module.Finite V W ∧
      GlobalTheory.LN.SplitOver ((Over.pullback (spMap (algebraMap V W))).obj G) (IsLocalRing.maximalIdeal W) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure V F)
  let := Ideal.Quotient.field m
  let ρ := Ideal.Quotient.mk m
  have := isAlgClosed_of_surjective ρ Ideal.Quotient.mk_surjective
  have hV : ∀ v ∈ IsLocalRing.maximalIdeal V, ρ (algebraMap V _ v) = 0 := fun v hv => by
    have := IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := V) m)
    rw [← this] at hv
    exact Ideal.Quotient.eq_zero_iff_mem.2 hv
  have l₀ : IsLocalHom (ρ.comp (algebraMap V _)) := isLocalHom_of_integral (V := V) _ fun v hv => by
    show ρ (algebraMap V _ v) ∈ _
    rw [hV v hv]; exact zero_mem _
  obtain ⟨s, hs, h⟩ := exists_finite_split
    (IsLocalRing.ResidueField.lift (ρ.comp (algebraMap V _))) G hG
  choose r hr using Ideal.Quotient.mk_surjective (I := m)
  obtain ⟨W, hd, hc, -, hf, -, hl, -, hW⟩ := exists_complete_dvr_finite_subalgebra V F
    (hs.toFinset.image fun x => (r x : F))
  have le : W ≤ integralClosure V F := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := V) (⟨x, hx⟩ : W)).map W.val
  let g := ρ.comp (Subalgebra.inclusion le).toRingHom
  have l₁ : IsLocalHom g := isLocalHom_of_integral (V := V) _ fun v hv => by
    show ρ (algebraMap V _ v) ∈ _
    rw [hV v hv]; exact zero_mem _
  refine ⟨W, hd, hc, hf, h W (algebraMap V W) (IsLocalRing.ResidueField.lift g) (RingHom.ext fun x => ?_) fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  · exact ⟨IsLocalRing.residue W ⟨r x, hW _ (Finset.mem_image.2 ⟨x, hs.mem_toFinset.2 hx, rfl⟩) (r x).2⟩, hr x⟩
end GlobalTheory.Ex.UnifModel
