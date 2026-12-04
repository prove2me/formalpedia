-- Prove2me | solution 1 for GlobalTheory.GenericPoints.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:06.549583+00:00
-- url     : https://prove2.me/submissions/4f110b11-e216-41d6-9deb-83d771aab757

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.GenericPoints
theorem _root_.solution {I : Ideal R} {D : Out.DegData R I} {A : Out.PolAV (Sp (FractionRing R))} {G : Over (Sp R)}
    [GrpObj G] [IsCommMonObj G] (U : Out.Unif I D A G) (k : ℕ) (hk : 1 ≤ k)
    (s : SecOver (pullback.snd G.hom (spMap (algebraMap R K)))
        (LB.LinComb U.LG.L (K := Fin 1) (fun _ => pullback.fst G.hom (spMap (algebraMap R K))) (fun _ => (k : ℤ)))) :
    ∃ (r : R) (σ : Out.H0 U.LG.L k), r ≠ 0 ∧ resGen G U.LG.L k σ = algebraMap R K r • s := by
  let e : FractionRing R ≃ₐ[R] K := FractionRing.algEquiv R K
  have e₁ : spMap e.symm.toRingEquiv.toRingHom ≫ spMap (algebraMap R K) = Out.jK R := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.symm.commutes x
  have e₂ : spMap e.toRingEquiv.toRingHom ≫ Out.jK R = spMap (algebraMap R K) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x
  have e₃ : spMap e.toRingEquiv.toRingHom ≫ spMap e.symm.toRingEquiv.toRingHom = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.apply_symm_apply x
  let h : pullback G.hom (Out.jK R) ⟶ pullback G.hom (spMap (algebraMap R K)) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap e.symm.toRingEquiv.toRingHom)
      (by rw [Category.assoc, e₁, pullback.condition])
  let h' : pullback G.hom (spMap (algebraMap R K)) ⟶ pullback G.hom (Out.jK R) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap e.toRingEquiv.toRingHom)
      (by rw [Category.assoc, e₂, pullback.condition])
  have a₁ : h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have a₂ : h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap e.symm.toRingEquiv.toRingHom := pullback.lift_snd _ _ _
  have b₁ : h' ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have b₂ : h' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap e.toRingEquiv.toRingHom := pullback.lift_snd _ _ _
  have hh : h' ≫ h = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, a₁, b₁, Category.id_comp]
    · rw [Category.assoc, a₂, reassoc_of% b₂, e₃, Category.id_comp, Category.comp_id]
  let s' := pullOver U.LG.L (fun _ : Fin 1 => (k : ℤ)) a₂ (φ' := fun _ => pullback.fst G.hom (Out.jK R))
    (fun _ => a₁.symm) s
  obtain ⟨F, ⟨r, hr, σ, f, H, -⟩, -⟩ := (U.expand k hk).1 s'
  refine ⟨r, σ, hr, ?_⟩
  have H' := (secScal_iff (π := G.hom) (pullback.condition (f := G.hom) (g := Out.jK R))
    (fun _ => (Category.comp_id _).symm) U.LG.isLB s' σ _ (algebraMap R (FractionRing R)) rfl r).1 H
  have H'' := congrArg (pullOver U.LG.L (fun _ : Fin 1 => (k : ℤ)) b₂
    (φ' := fun _ => pullback.fst G.hom (spMap (algebraMap R K))) (fun _ => b₁.symm)) H'
  rw [map_smulₛₗ] at H''
  refine Eq.trans ?_ (H''.trans ?_)
  · refine sec_ext' U.LG.isLB fun y J hJ => ?_
    refine (sval_pullOver _ _ _ _ hJ).trans (Eq.trans ?_
      ((sval_pullOver _ _ _ _ hJ).trans (sval_pullOver _ _ _ _ hJ)).symm)
    rw [Category.assoc, b₁]
  · refine congrArg₂ (· • ·) (e.commutes r) (sec_ext' U.LG.isLB fun y J hJ => ?_)
    refine ((sval_pullOver _ _ _ _ hJ).trans (sval_pullOver _ _ _ _ hJ)).trans ?_
    rw [Category.assoc, hh, Category.comp_id]
end GlobalTheory.GenericPoints
