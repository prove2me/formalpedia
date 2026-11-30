-- Prove2me | solution 1 for GlobalTheory.MapToProj.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:37:30.36329+00:00
-- url     : https://prove2.me/submissions/0dacb4a2-4504-42ec-a7a9-13a5f7af306d

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_MapToProj_ratio_gs
import Theorems.hex_06.hex_b9.Thm_GlobalTheory_MapToProj_gs_cst
import Theorems.hex_ae.hex_c9.Thm_GlobalTheory_SecRingIso_exists_hom_of_ringHom
import Theorems.hex_0b.hex_0b.Thm_GlobalTheory_SecRingIso_hom_ext_spec
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.MapToProj
open MvPolynomial TopologicalSpace SecRingIso LBGerm
variable {R : Type} [CommRing R] {X X' Y Z : Scheme.{0}} {H : LB X} {H' : LB X'} {n : ℕ}
  {s : Fin (n + 1) → H.Sec} {s' : Fin (n + 1) → H'.Sec}
namespace GlobalTheory.MapToProj
theorem _root_.solution (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R)) {i : Fin (n + 1)}
    (ha : IsAffineOpen (nonzeroLocus (s i))) {r : Fin (n + 1) → Γ(X, nonzeroLocus (s i))}
    (hr : IsRatioFamily s i r) (hs : Function.Surjective (eval₂Hom (cst f _) r))
    {r' : Fin (n + 1) → Γ(X', nonzeroLocus (s' i))} (hr' : IsRatioFamily s' i r')
    (hk : RingHom.ker (eval₂Hom (cst f _) r) ≤ RingHom.ker (eval₂Hom (cst f' _) r')) :
    ∃ φ : (nonzeroLocus (s' i)).toScheme ⟶ X, φ ≫ f = (nonzeroLocus (s' i)).ι ≫ f' ∧
      Propor s s' φ (nonzeroLocus (s' i)).ι := by
  obtain ⟨φ, hφ, hg⟩ := exists_hom_of_ringHom ha (nonzeroLocus (s' i))
    ((eval₂Hom (cst f _) r).liftOfSurjective hs ⟨_, hk⟩)
  have hp : ∀ p z, gs φ z _ (eval₂Hom (cst f _) r p) =
      gs (nonzeroLocus (s' i)).ι z _ (eval₂Hom (cst f' _) r' p) := fun p z => by
    rw [hg, RingHom.liftOfSurjective_comp_apply]
  have hz : ∀ z : (nonzeroLocus (s' i)).toScheme, (nonzeroLocus (s' i)).ι z ∈ nonzeroLocus (s' i) := fun z => z.2
  refine ⟨φ, hom_ext_spec fun c z => ?_, fun z => ?_⟩
  · have e := hp (C c) z
    rwa [eval₂Hom_C, eval₂Hom_C, gs_cst f _ z _ (hφ z), gs_cst f' _ z _ (hz z)] at e
  · have e : ∀ j, gs φ z _ (r j) = gs (nonzeroLocus (s' i)).ι z _ (r' j) := fun j => by
      have e := hp (MvPolynomial.X j) z
      rwa [eval₂Hom_X', eval₂Hom_X'] at e
    refine ⟨fun a => ?_, fun a b k k' hk hk' => ?_⟩
    · obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus (hφ z)
      obtain ⟨k', hk'⟩ := exists_chart_of_mem_nonzeroLocus (hz z)
      rw [mem_nonzeroLocus_iff_pull _ φ z hk, mem_nonzeroLocus_iff_pull _ _ z hk', ratio_gs hr φ z (hφ z) hk a,
        ratio_gs hr' _ z (hz z) hk' a, IsUnit.mul_iff, IsUnit.mul_iff, e,
        and_iff_left ((mem_nonzeroLocus_iff_pull _ φ z hk).1 (hφ z)),
        and_iff_left ((mem_nonzeroLocus_iff_pull _ _ z hk').1 (hz z))]
    · rw [ratio_gs hr φ z (hφ z) hk a, ratio_gs hr φ z (hφ z) hk b, ratio_gs hr' _ z (hz z) hk' a,
        ratio_gs hr' _ z (hz z) hk' b, e, e]
      ring
end GlobalTheory.MapToProj
