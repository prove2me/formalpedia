-- Prove2me | solution 1 for GlobalTheory.LieAway.lie_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:13:58.479015+00:00
-- url     : https://prove2.me/submissions/d095a842-abce-4eae-b7d2-26690de0120c

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_LieAway_isTangent_of_tanS
import Theorems.hex_bf.hex_8d.Thm_GlobalTheory_LieAway_pushR_resL
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_LieAway_pushR_smul
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_LieAway_hom_smul_eq
import Theorems.hex_cf.hex_6a.Thm_GlobalTheory_LieAway_resL_add
import Theorems.hex_db.hex_3a.Thm_GlobalTheory_LieAway_resL_smul
import Theorems.hex_36.hex_31.Thm_GlobalTheory_LieAway_tan_away_uniq
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_LieAway_tan_away_lift
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_c4.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
namespace GlobalTheory.LieAway
theorem _root_.solution {R O O' : Type} [CommRing R] [CommRing O] [CommRing O'] (G : Over (Sp R)) [GrpObj G]
    [IsCommMonObj G] [Smooth G.hom] (a : OAct O G) (r : R) (a' : OAct O' (ReciprocityTheory.ChartRestriction.G.Chart.Gs G r)) :
    Nonempty (ReciprocityTheory.ChartRestriction.G.Chart.Chart (ReciprocityTheory.ChartRestriction.G.Chart.Gs G r)) →
    Nonempty (LocalizedModule (Submonoid.powers r) (GlobalTheory.Serre.Lie a) ≃ₗ[Localization.Away r] GlobalTheory.Serre.Lie a') := by
  intro hr
  have : ∀ s : R, Smooth (Chart.Gs G s).hom := fun s => show Smooth (pullback.snd G.hom _) from inferInstance
  letI : Module R (GlobalTheory.Serre.Lie a') := Module.compHom _ (algebraMap R (Localization.Away r))
  haveI : IsScalarTower R (Localization.Away r) (GlobalTheory.Serre.Lie a') :=
    ⟨fun x y z => by rw [Algebra.smul_def]; exact mul_smul _ y z⟩
  let ρ : GlobalTheory.Serre.Lie a →ₗ[R] GlobalTheory.Serre.Lie a' :=
    { toFun := resL r a a'
      map_add' := resL_add r a a'
      map_smul' := resL_smul r a a' }
  have hρ : ∀ v, Chart.pushR G (ρ v).hom =
      Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ v.hom := pushR_resL r a a'
  haveI : IsLocalizedModule (Submonoid.powers r) ρ := by
    refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
    · rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away r) x
      have hx : ∀ m : GlobalTheory.Serre.Lie a',
          (algebraMap R (Module.End R (GlobalTheory.Serre.Lie a')) x) m = (u : Localization.Away r) • m := fun m => by
        rw [Module.algebraMap_end_apply, hu]; rfl
      refine ⟨fun m₁ m₂ e => ?_, fun m => ⟨(↑u⁻¹ : Localization.Away r) • m, ?_⟩⟩
      · rw [hx, hx] at e
        have := congrArg (fun z => (↑u⁻¹ : Localization.Away r) • z) e
        simp only [smul_smul, Units.inv_mul, one_smul] at this
        exact this
      · rw [hx, smul_smul, Units.mul_inv, one_smul]
    · have hy : Chart.TanS (Chart.pushR G y.hom) := (isTangent_iff_tanS r y.hom).mp y.isTangent
      obtain ⟨N, w, hw, he⟩ := tan_away_lift r hr hy
      refine ⟨(GlobalTheory.Serre.Lie.mk a w (isTangent_of_tanS hw), ⟨r ^ N, N, rfl⟩), ?_⟩
      ext1
      apply Chart.pushR_inj G
      rw [hρ, GlobalTheory.Serre.Lie.hom_mk, he]
      change Chart.pushR G ((algebraMap R (Localization.Away r) (r ^ N)) • y).hom = _
      rw [pushR_smul, map_pow]
    · have h0 : ρ (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have h1 : Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ (x₁ - x₂).hom = 1 := by
        rw [← hρ, h0, GlobalTheory.Serre.Lie.hom_zero, Chart.pushR_one]
      obtain ⟨N, hN⟩ := tan_away_uniq r (tanS_of_isTangent (x₁ - x₂).isTangent) h1
      refine ⟨⟨r ^ N, N, rfl⟩, ?_⟩
      rw [← sub_eq_zero, ← smul_sub]
      ext1
      rw [Submonoid.smul_def, hom_smul_eq, hN, GlobalTheory.Serre.Lie.hom_zero]
  exact ⟨(IsLocalizedModule.iso (Submonoid.powers r) ρ).extendScalarsOfIsLocalization (Submonoid.powers r)
    (Localization.Away r)⟩
end GlobalTheory.LieAway
