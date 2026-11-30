-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.phii_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:57.227765+00:00
-- url     : https://prove2.me/submissions/aff6f9d5-a3b9-44cf-be9a-3bc30a69a6ff

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_2e.hex_52.Thm_Formalism_MainNotions_LiftingTheory_liftb_Q_unit
import Theorems.hex_d0.hex_e7.Thm_Formalism_MainNotions_LiftingTheory_phii_finite
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    {d : ℕ} (β : Module.Basis (Fin d) W.EE (W.DD T)) (c : Fin d → W.EE)
    (h : ∑ t, c t • W.φD T (β t) = 0) : c = 0 := by
  have hfin := phii_finite W T hT
  let L : (Fin d → W.EE) →ₗ[W.EE] W.DD T := Fintype.linearCombination W.EE fun t => W.φD T (β t)
  have hL : ∀ c, L c = ∑ t, c t • W.φD T (β t) := fun c => Fintype.linearCombination_apply _ _ _
  have hφ : ∀ y, W.φD T y ∈ LinearMap.range L := by
    intro y
    refine ⟨fun t => W.φE (β.equivFun y t), ?_⟩
    rw [hL]
    conv_rhs => rw [← β.sum_equivFun y, map_sum]
    exact Finset.sum_congr rfl fun t _ => (W.φD_smul T _ _).symm
  have hN : ∀ m ∈ W.N T, m ∈ LinearMap.range L := by
    intro m hm
    obtain ⟨k, hk⟩ := W.N_φinv T m hm
    have h1 : Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))) ≤
        (LinearMap.range L).restrictScalars (LetA O n) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, _, rfl⟩
      exact hφ y
    have h2 : W.Q ^ k • m ∈ LinearMap.range L := h1 hk
    rw [← algebraMap_smul W.EE, map_pow] at h2
    obtain ⟨u, hu⟩ := (liftb_Q_unit W).pow k
    rw [← hu] at h2
    have h3 := (LinearMap.range L).smul_mem ((u⁻¹ : W.EEˣ) : W.EE) h2
    rwa [smul_smul, Units.inv_mul, one_smul] at h3
  have hsurj : Function.Surjective L := by
    intro y
    exact (W.N_base T hT).inductionOn y (fun y => y ∈ LinearMap.range L)
      (Submodule.zero_mem _) (fun m => hN m m.2) (fun e y hy => Submodule.smul_mem _ e hy)
      (fun y₁ y₂ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
  have hinj : Function.Injective (L ∘ₗ β.equivFun.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (hsurj.comp β.equivFun.surjective)
  have h0 : (L ∘ₗ β.equivFun.toLinearMap) (β.equivFun.symm c) = 0 := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hL, h]
  have h4 := hinj (h0.trans (map_zero _).symm)
  have h5 := congrArg β.equivFun h4
  rwa [LinearEquiv.apply_symm_apply, map_zero] at h5
end Formalism.MainNotions.LiftingTheory
