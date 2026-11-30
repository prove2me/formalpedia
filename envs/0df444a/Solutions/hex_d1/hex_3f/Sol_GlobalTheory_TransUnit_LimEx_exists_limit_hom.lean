-- Prove2me | solution 1 for GlobalTheory.TransUnit.LimEx.exists_limit_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:49.698241+00:00
-- url     : https://prove2.me/submissions/b36e3147-4e38-4478-81fd-6bf47505296f

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_77.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPoints
import Theorems.hex_73.hex_be.Thm_GlobalTheory_TransUnit_LimEx_isLocalRing_jet
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_TransUnit_LimEx_exists_ringHom_of_jets
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_bd.hex_f2.Thm_GlobalTheory_FrameBiextId_ps_ext
import Theorems.hex_20.hex_ed.Thm_GlobalTheory_RegularGerm_map_injective
import Theorems.hex_ae.hex_d7.Thm_GlobalTheory_existsUnique_factor_stalk
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.LimEx
variable {V : Type} [CommRing V] {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.TransUnit.LimEx
theorem _root_.solution [IsLocalRing V] {Y : Scheme.{0}} (p : Y ⟶ Spec (.of V))
    (x : ∀ m, Spec (.of (Jet V κ m)) ⟶ Y)
    (hx : ∀ m, Spec.map (CommRingCat.ofHom
      ((jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) : Jet V κ (m + 1) →+* Jet V κ m)) ≫ x (m + 1) = x m)
    (hp : ∀ m, x m ≫ p = Spec.map (CommRingCat.ofHom (algebraMap V (Jet V κ m)))) :
    ∃ g : Spec (.of (MvPowerSeries κ V)) ⟶ Y,
      g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap V (MvPowerSeries κ V))) ∧
      ∀ m, Spec.map (CommRingCat.ofHom ((jetA κ m : MvPowerSeries κ V →ₐ[V] Jet V κ m) :
        MvPowerSeries κ V →+* Jet V κ m)) ≫ g = x m := by
  have hloc := fun m => isLocalRing_jet (V := V) (κ := κ) m
  let y : Y := x 0 (closedPoint (Jet V κ 0))
  have hy : ∀ m, x m (closedPoint (Jet V κ m)) = y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih, ← hx m]
      refine Eq.trans ?_ (Scheme.Hom.comp_apply _ _ _).symm
      have : IsLocalHom (CommRingCat.ofHom
          ((jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) : Jet V κ (m + 1) →+* Jet V κ m)).hom :=
        IsLocalHom.of_surjective _ (fun a => by
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact ⟨Ideal.Quotient.mk _ q, rfl⟩)
      have h1 := Spec_closedPoint (f := CommRingCat.ofHom
          ((jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) : Jet V κ (m + 1) →+* Jet V κ m))
      exact congrArg (x (m + 1)) h1.symm
  choose φ hφ using fun m => (GlobalTheory.existsUnique_factor_stalk (x m) (hy m)).exists
  have hc : ∀ m a, (jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) ((φ (m + 1)).hom a) = (φ m).hom a := by
    intro m a
    have h1 : Spec.map (CommRingCat.ofHom
        ((jetTrunc : Jet V κ (m + 1) →ₐ[V] Jet V κ m) : Jet V κ (m + 1) →+* Jet V κ m)) ≫
        Spec.map (φ (m + 1)) = Spec.map (φ m) := by
      rw [← cancel_mono (Y.fromSpecStalk y), Category.assoc, hφ, hφ, hx m]
    rw [← Spec.map_comp] at h1
    exact congr($(Spec.map_injective h1).hom a)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_of_jets (fun m => (φ m).hom) hc
  obtain ⟨s, hs⟩ := Spec.map_surjective (Y.fromSpecStalk y ≫ p)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk y, ?_, fun m => ?_⟩
  · rw [Category.assoc, ← hs, ← Spec.map_comp]
    congr 1
    ext1
    refine RingHom.ext fun c => FrameBiextId.ps_ext fun m => ?_
    have h1 : Spec.map (φ m) ≫ Spec.map s = Spec.map (CommRingCat.ofHom (algebraMap V (Jet V κ m))) := by
      rw [hs, ← Category.assoc, hφ, hp]
    rw [← Spec.map_comp] at h1
    have h2 : (φ m).hom (s.hom c) = algebraMap V (Jet V κ m) c := congr($(Spec.map_injective h1).hom c)
    exact ((hψ m (s.hom c)).trans h2).trans ((jetA κ m).commutes c).symm
  · rw [← hφ m, ← Spec.map_comp_assoc]
    congr 2
    ext1
    exact RingHom.ext fun a => hψ m a
end GlobalTheory.TransUnit.LimEx
