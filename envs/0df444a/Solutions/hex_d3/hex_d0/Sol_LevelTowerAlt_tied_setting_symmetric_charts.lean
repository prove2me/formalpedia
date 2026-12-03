-- Prove2me | solution 1 for LevelTowerAlt.tied_setting_symmetric_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:37:08.105156+00:00
-- url     : https://prove2.me/submissions/53a4abb9-5b66-473d-82e1-5ea1daf02334

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts
import Theorems.hex_ee.hex_be.Thm_LevelTowerAlt_Conj_eventually_margin
import Theorems.hex_79.hex_f3.Thm_LevelTowerAlt_Conj_symmH_smooth
import Theorems.hex_b0.hex_8d.Thm_LevelTowerAlt_Conj_symmH_conj
import Theorems.hex_e9.hex_45.Thm_LevelTowerAlt_Conj_regularised_conj
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_CompanionTheory_Relay_vertical_factor_smooth_hermitian_metric
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_T_regularized_weight_dominates_eventually
import Theorems.hex_8a.hex_a7.Thm_GlobalTheory_T_vertical_factor_smooth_hermitian_metric
import Theorems.hex_f4.hex_81.Thm_LevelTowerAlt_eval_conjVec
import Theorems.hex_bf.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_conj_b18b08bf7075
import Theorems.hex_3a.hex_51.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_h_648a407c6327


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D) (M : XModel D) (w : ((Σ k, J k) → ℂ) → ℝ) (S' : BoundedRegularisationSetting M D.Xo Hd.aMu w) (κ : Equiv.Perm (Fin S'.B.N)), S'.IsTied → SymmCharts M S'.B.toPotentialCharts κ → (∀ v, S'.ρ.toFun (star v) = S'.ρ.toFun v) → (∀ j, ∀ z ∈ mcPts (mCoordIdeal D.y), S'.η (κ j) (M.proj (conjVec z)) = S'.η j (M.proj z)) → IsConjInvariantH S'.ref → (∀ z ∈ mcPts (mCoordIdeal D.y), S'.B.ph (M.proj (conjVec z)) = S'.B.ph (M.proj z)) → ConjU S' := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D Hd M w S' κ hT hS hρ hη hrefc hph
  intro B p q _ _ _
  have hev := (GlobalTheory.T.regularized_weight_dominates_eventually K J II Ψ Ω W D Hd M w S' hT).and
    (LevelTowerAlt.Conj.eventually_margin S'.B.toPotentialCharts)
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨t₀, ht₀, fun t' ht' ht'le => ?_⟩
  obtain ⟨⟨-, -, hMU⟩, hm⟩ := hsub ⟨ht', ht'le⟩
  obtain ⟨hsm, hdeg, hlog⟩ := hMU B p q
  apply smoothRepConj_conj
  refine ⟨LevelTowerAlt.Conj.symmH (MUc Hd S' B p q t'), hdeg, LevelTowerAlt.Conj.symmH_smooth hsm,
    LevelTowerAlt.Conj.symmH_conj _, ?_⟩
  intro z hz
  have hcz : conjVec z ∈ mcPts (mCoordIdeal D.y) :=
    ⟨LevelTowerAlt.conjVec_ne hz.1, fun f hf => by rw [LevelTowerAlt.eval_conjVec, hz.2 f hf, map_zero]⟩
  have h1 : S'.ref.h (conjVec z) = S'.ref.h z := hrefc z
  have h2 : S'.bregWeight t' (M.proj (conjVec z)) = S'.bregWeight t' (M.proj z) :=
    LevelTowerAlt.Conj.regularised_conj S'.B κ hS S'.ρ hρ S'.η hη hph ht' hm (S'.e1 t') hz
  have h3 : ∀ r ∈ D.SB B, D.vertFactor r (conjVec z) = D.vertFactor r z := by
    intro r hr
    have hrS : r ∈ D.S := (Finset.mem_filter.1 hr).1
    obtain ⟨A, -, -, hAc, hAv⟩ := (GlobalTheory.T.vertical_factor_smooth_hermitian_metric K J II Ψ Ω W D r hrS).1
    rw [← hAv _ hz, ← hAv _ hcz]
    exact hAc z
  have h4 : D.A'.h (conjVec z) = D.A'.h z := D.A'_conj z
  have heq : (MUc Hd S' B p q t').h (conjVec z) = (MUc Hd S' B p q t').h z := by
    have p1 := (MUc Hd S' B p q t').pos z hz.1
    have p2 := (MUc Hd S' B p q t').pos (conjVec z) hcz.1
    apply Real.log_injOn_pos (Set.mem_Ioi.2 p2) (Set.mem_Ioi.2 p1)
    rw [hlog _ hcz, hlog _ hz, h1, h2, Finset.sum_congr rfl (fun r hr => by rw [h3 r hr]), h4]
  show ((MUc Hd S' B p q t').h z + (MUc Hd S' B p q t').h (conjVec z)) / 2 = _
  rw [heq, add_self_div_two]
  exact smoothRepConj_h _ hz
end LevelTowerAlt
