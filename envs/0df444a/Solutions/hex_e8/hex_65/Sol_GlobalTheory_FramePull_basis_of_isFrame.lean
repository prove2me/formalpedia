-- Prove2me | solution 1 for GlobalTheory.FramePull.basis_of_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:36.050116+00:00
-- url     : https://prove2.me/submissions/c0dac61e-8269-4922-90f5-94bbb4a338d6

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_c8.hex_94.Thm_GlobalTheory_FramePull_sec_ext_of_inj
import Theorems.hex_a3.hex_47.Thm_GlobalTheory_FramePull_exists_isPull
import Theorems.hex_35.hex_1c.Thm_GlobalTheory_FramePull_isPull_of_lin
import Theorems.hex_d6.hex_e8.Thm_GlobalTheory_FramePull_basis_of_retract
import Theorems.hex_35.hex_23.Thm_GlobalTheory_FramePull_whisker_isPullback
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_b3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isDominant_jK
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S : Scheme.{0}} {G : Over S} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.FramePull
theorem _root_.solution [Flat G.hom] (hL : L.IsLB) {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (x : Sp (FractionRing R) ⟶ S) {n : ℕ} (f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x)))
    (H : IsFrame G L N x f) : BasisAlong G L N (𝟙 _) f := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let C : K →+* PowerSeries K := PowerSeries.C
  have hV : CDvr (PowerSeries K) := ⟨inferInstance, by rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance,
    charZero_of_injective_ringHom (f := C) C.injective⟩
  have hh : spMap ((algebraMap (PowerSeries K) (FractionRing (PowerSeries K))).comp C) ≫ x =
      jK (PowerSeries K) ≫ spMap C ≫ x := by
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  obtain ⟨b', hb', hs⟩ := H (PowerSeries K) hV (C.comp (algebraMap R K))
    ((algebraMap (PowerSeries K) (FractionRing (PowerSeries K))).comp C) (fun _ => rfl) (spMap C ≫ x) hh
  let p : Over.mk (spMap C ≫ x) ⟶ Over.mk x := Over.homMk (spMap C) rfl
  have hcc : spMap (PowerSeries.constantCoeff (R := K)) ≫ spMap C = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, PowerSeries.constantCoeff_comp_C, CommRingCat.ofHom_id, Spec.map_id]
  let e : Over.mk x ⟶ Over.mk (spMap C ≫ x) := Over.homMk (spMap (PowerSeries.constantCoeff (R := K)))
    (by show _ ≫ spMap C ≫ x = x; rw [← Category.assoc, hcc, Category.id_comp])
  refine basis_of_retract (p := p) (e := e) (Over.OverMorphism.ext hcc) (fun i => ?_) hb'
  obtain ⟨s, h₁, h₂⟩ := hs i
  obtain ⟨f', hf'⟩ := exists_isPull p (f i)
  let κ : Over.mk (jK (PowerSeries K) ≫ spMap C ≫ x) ⟶ Over.mk (spMap C ≫ x) := Over.homMk (jK (PowerSeries K)) rfl
  have : IsDominant (jK (PowerSeries K)) := DVR.isDominant_jK
  have : IsSchemeTheoreticallyDominant κ.left := IsSchemeTheoreticallyDominant.of_isDominant (jK (PowerSeries K))
  have : QuasiCompact κ.left := inferInstanceAs (QuasiCompact (jK (PowerSeries K)))
  have : Flat (fst (Over.mk (spMap C ≫ x)) G).left := inferInstanceAs (Flat (pullback.fst (spMap C ≫ x) G.hom))
  have : IsSchemeTheoreticallyDominant (κ ▷ G).left :=
    IsSchemeTheoreticallyDominant.of_isPullback (whisker_isPullback κ).flip
  have : QuasiCompact (κ ▷ G).left := MorphismProperty.of_isPullback (whisker_isPullback κ).flip inferInstance
  have : f' = b' i := sec_ext_of_inj (φ := fun _ : Fin 1 => (snd (Over.mk (spMap C ≫ x)) G).left)
    (ε := fun _ => (N : ℤ)) hL (κ ▷ G).left (κ ▷ G).left.app_injective fun y J hJ => by
      have a₁ := isPull_of_lin h₁ _ (𝟙 _) y J hJ
      have a₂ := isPull_of_lin h₂ _ (𝟙 _) y J hJ
      rw [Category.id_comp] at a₁ a₂
      refine (hf' _ _ y J hJ).trans (Eq.trans ?_ (a₁.symm.trans a₂))
      rw [← Over.comp_left, ← comp_whiskerRight]
      congr 3
      exact Over.OverMorphism.ext (Spec.map_comp _ _).symm
  exact this ▸ hf'
end GlobalTheory.FramePull
