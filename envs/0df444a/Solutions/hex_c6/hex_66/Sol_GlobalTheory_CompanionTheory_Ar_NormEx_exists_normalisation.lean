-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.NormEx.exists_normalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:42:36.16837+00:00
-- url     : https://prove2.me/submissions/8e132700-7bf8-48bf-8ba0-d9aaf00c9f6f

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CentreSetDominatingPointStatement
import Definitions.hex_e5.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesRegAtLocalStatement
import Definitions.hex_80.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFiniteStatement
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_23.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsChartIntegralStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_b3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionsTwoComponentsStatement
import Definitions.hex_dd.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralFractionStatement
import Definitions.hex_33.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralClosureFiniteStatement
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisation
import Theorems.hex_28.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_int_trans
import Theorems.hex_4c.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_exists_ne
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_join_chart
import Theorems.hex_01.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_map_chRing
import Theorems.hex_b5.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_normal_of_charts
import Theorems.hex_7b.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_chart_over
import Theorems.hex_61.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_normAt_of_charts
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0c.hex_05.Thm_GlobalTheory_T_chart_ring_integral_closure_finite
import Theorems.hex_0e.hex_49.Thm_GlobalTheory_T_chart_ring_integral_fraction
import Theorems.hex_03.hex_60.Thm_GlobalTheory_T_dominating_model_chart_compat
import Theorems.hex_cd.hex_4b.Thm_GlobalTheory_T_existsUnique_dominating_map
import Theorems.hex_db.hex_36.Thm_GlobalTheory_T_integral_closure_chart_span
import Theorems.hex_00.hex_77.Thm_GlobalTheory_T_join_coords_chart_integral
import Theorems.hex_47.hex_fd.Thm_GlobalTheory_T_projective_model_nonempty
import Theorems.hex_ee.hex_34.Thm_GlobalTheory_T_regAt_chart_localization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NormEx
namespace GlobalTheory.CompanionTheory.Ar.NormEx
theorem _root_.solution : ∀ (o : Type) [CommRing o] [Algebra.EssFiniteType ℤ o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [FiniteDimensional Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω'], ∃ (κ' : Type) (_ : Finite κ') (y : κ' → Ω') (M' : PModel o y) (f : M'.X ⟶ M.X), Dominates M'.ξ M.ξ f (algebraMap Ω Ω') ∧ Flat.NormalCpt M'.ξ ∧ IsFinite f ∧ ∀ p : Cpt M.ξ, NormAt M'.ξ f (algebraMap Ω Ω') p := by
  intro o _ _ Ω _ _ κ _ x M Ω' _ _ _ _ _
  have hinj : ∀ c, x c ≠ 0 → algebraMap Ω Ω' (x c) ≠ 0 := fun c hc => by
    simpa using hc
  have hinj' : ∀ c, algebraMap Ω Ω' (x c) ≠ 0 → x c ≠ 0 := fun c hc h => hc (by simp [h])
  obtain ⟨d, n, z, hz1, hz2⟩ := GlobalTheory.T.integral_closure_chart_span o Ω' κ (fun k => algebraMap Ω Ω' (x k))
    (fun c hc => GlobalTheory.T.chart_ring_integral_closure_finite M Ω' c (hinj' c hc))
  set x' : κ → Ω' := fun k => algebraMap Ω Ω' (x k) with hx'
  set y := joinCo (RingHom.id Ω') x' z with hy
  obtain ⟨c₀, hc₀⟩ := exists_ne M
  have hyne : ∀ c, x c ≠ 0 → y (c, Sum.inl c) ≠ 0 := fun c hc => by
    simp only [hy, joinCo, RingHom.id_apply, hz1]
    exact mul_ne_zero (hinj c hc) (pow_ne_zero _ (hinj c hc))
  have hJ := fun c (hc : x c ≠ 0) a (ha : IsIntegral (chRing o x' c) a) =>
    join_chart (o := o) x' d n z hz1 hz2 c (hinj c hc) a ha
  obtain ⟨M'⟩ : Nonempty (PModel o y) := GlobalTheory.T.projective_model_nonempty o Ω' (κ × (κ ⊕ Fin n)) y
    ⟨(c₀, Sum.inl c₀), hyne c₀ hc₀, fun a => by
      obtain ⟨b, v, hb, hv, hv0, rfl⟩ := GlobalTheory.T.chart_ring_integral_fraction M Ω' c₀ hc₀ a
      exact ⟨b, hJ c₀ hc₀ b hb, v, hJ c₀ hc₀ v (isIntegral_algebraMap (x := (⟨v, hv⟩ : chRing o x' c₀))), rfl⟩⟩
  have hT := GlobalTheory.T.join_coords_chart_integral o Ω' κ x' d n z M' hz1 hz2
  have hB : ∀ c, x c ≠ 0 → ∀ a : Ω', a ∈ chRing o y (c, Sum.inl c) ↔ IsIntegral (chRing o x' c) a :=
    fun c hc => (hT c (hinj c hc)).1
  have hC : ∀ c, x c ≠ 0 → ∀ p' : Cpt M'.ξ, (∀ j, x' j / x' c ∈ regAt M'.ξ p') → InChart M'.ξ y (c, Sum.inl c) p' :=
    fun c hc => (hT c (hinj c hc)).2
  have hcov : ∀ p' : Cpt M'.ξ, ∃ c, x c ≠ 0 ∧ InChart M'.ξ y (c, Sum.inl c) p' := by
    intro p'
    obtain ⟨⟨c, k⟩, h0, h1⟩ := M'.tie.cover p'
    have hc' : x' c ≠ 0 := left_ne_zero_of_mul h0
    have hk : z k ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨c, hinj' c hc', hC c (hinj' c hc') p' fun j => ?_⟩
    have := h1 (j, k)
    simp only [hy, joinCo, RingHom.id_apply] at this
    rwa [mul_div_mul_right _ _ hk] at this
  have hreg : ∀ (c : κ) (p' : Cpt M'.ξ), InChart M'.ξ y (c, Sum.inl c) p' → ∀ a ∈ chRing o x c, algebraMap Ω Ω' a ∈ regAt M'.ξ p' := by
    intro c p' hp a ha
    have hc : x c ≠ 0 := hinj' c (left_ne_zero_of_mul hp.1)
    exact (GlobalTheory.T.regAt_chart_localization o Ω' _ y M' _ p' hp).1 _ ((hB c hc _).2
      (isIntegral_algebraMap (x := (⟨_, map_chRing x Ω' c a ha⟩ : chRing o x' c))))
  obtain ⟨f, hf, -⟩ := GlobalTheory.T.existsUnique_dominating_map o Ω κ x M o Ω' _ y M' (algebraMap Ω Ω') fun p' => by
    obtain ⟨c, hc, hp⟩ := hcov p'
    exact ⟨c, hc, hreg c p' hp⟩
  have hN : Flat.NormalCpt M'.ξ := by
    refine normal_of_charts M' {q | ∃ c, x c ≠ 0 ∧ q = (c, Sum.inl c)} (fun p' => ?_) ?_
    · obtain ⟨c, hc, hp⟩ := hcov p'
      exact ⟨_, ⟨c, hc, rfl⟩, hp⟩
    · rintro _ ⟨c, hc, rfl⟩ a ha
      rw [hB c hc]
      refine int_trans (chRing o x' c) (chRing o y (c, Sum.inl c)) (fun b hb => (hB c hc b).2
        (isIntegral_algebraMap (x := (⟨b, hb⟩ : chRing o x' c)))) (fun b hb => (hB c hc b).1 hb) a ha
  refine ⟨_, inferInstance, y, M', f, hf, hN, ?_, fun p => ?_⟩
  · refine GlobalTheory.T.dominating_model_chart_compat M Ω' M' f (fun c => (c, Sum.inl c)) hf hyne
      (fun c hc p' => chart_over M Ω' M' f _ hf (fun c hc a ha => (hB c hc a).2 ha) hC c hc p') fun c hc => ?_
    refine ⟨(Set.finite_range fun k => z k / x' c ^ d).toFinset, fun a => ?_⟩
    rw [Set.Finite.coe_toFinset]
    exact (hB c hc a).trans (hz2 c (hinj c hc) a)
  · exact normAt_of_charts M Ω' M' f (fun c => (c, Sum.inl c)) hf hyne hB hC hN p
end GlobalTheory.CompanionTheory.Ar.NormEx
