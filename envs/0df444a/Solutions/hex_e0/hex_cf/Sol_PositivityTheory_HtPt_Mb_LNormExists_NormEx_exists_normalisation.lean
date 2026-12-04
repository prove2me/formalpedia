-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LNormExists.NormEx.exists_normalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:10:24.880811+00:00
-- url     : https://prove2.me/submissions/4a4bdef0-2fb1-4065-8223-d040b1b8afd6

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GenfibMap
import Definitions.hex_14.hex_7f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinClosure
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_c2.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLMorph
import Definitions.hex_f3.hex_ee.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormChart
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_16.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentreUnique
import Definitions.hex_db.hex_99.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFracExt
import Definitions.hex_05.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFiniteExt
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_93.hex_17.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormExists
import Theorems.hex_21.hex_90.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_int_trans
import Theorems.hex_65.hex_32.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_exists_ne
import Theorems.hex_4b.hex_15.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_join_chart
import Theorems.hex_da.hex_94.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_map_chRing
import Theorems.hex_c6.hex_a9.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_normal_of_charts
import Theorems.hex_71.hex_bb.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_chart_over
import Theorems.hex_07.hex_68.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_normAt_of_charts
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_03.hex_60.Thm_GlobalTheory_T_dominating_model_chart_compat
import Theorems.hex_db.hex_36.Thm_GlobalTheory_T_integral_closure_chart_span
import Theorems.hex_47.hex_fd.Thm_GlobalTheory_T_projective_model_nonempty
import Theorems.hex_43.hex_2f.Thm_PositivityTheory_HtPt_Ma_regat_loc
import Theorems.hex_f8.hex_d3.Thm_PositivityTheory_HtPt_Mb_finite_ext
import Theorems.hex_32.hex_52.Thm_PositivityTheory_HtPt_Mb_frac_ext
import Theorems.hex_a6.hex_3d.Thm_PositivityTheory_HtPt_Mb_morph
import Theorems.hex_cd.hex_6a.Thm_PositivityTheory_HtPt_Mb_norm_chart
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LNormExists PositivityTheory.HtPt.Mb.LNormExists.NormEx
namespace PositivityTheory.HtPt.Mb.LNormExists.NormEx
theorem _root_.solution : ∀ (o : Type) [CommRing o] [Algebra.EssFiniteType ℤ o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [FiniteDimensional Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω'], ∃ (κ' : Type) (_ : Finite κ') (y : κ' → Ω') (M' : PModel o y) (f : M'.X ⟶ M.X), Dominates M'.ξ M.ξ f (algebraMap Ω Ω') ∧ Flat.NormalCpt M'.ξ ∧ IsFinite f ∧ ∀ p : Cpt M.ξ, NormAt M'.ξ f (algebraMap Ω Ω') p := by
  intro o _ _ Ω _ _ κ _ x M Ω' _ _ _ _ _
  have hinj : ∀ c, x c ≠ 0 → algebraMap Ω Ω' (x c) ≠ 0 := fun c hc => by
    simpa using hc
  have hinj' : ∀ c, algebraMap Ω Ω' (x c) ≠ 0 → x c ≠ 0 := fun c hc h => hc (by simp [h])
  obtain ⟨d, n, z, hz1, hz2⟩ := GlobalTheory.T.integral_closure_chart_span o Ω' κ (fun k => algebraMap Ω Ω' (x k))
    (fun c hc => PositivityTheory.HtPt.Mb.finite_ext M Ω' c (hinj' c hc))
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
      obtain ⟨b, v, hb, hv, hv0, rfl⟩ := PositivityTheory.HtPt.Mb.frac_ext M Ω' c₀ hc₀ a
      exact ⟨b, hJ c₀ hc₀ b hb, v, hJ c₀ hc₀ v (isIntegral_algebraMap (x := (⟨v, hv⟩ : chRing o x' c₀))), rfl⟩⟩
  have hT := PositivityTheory.HtPt.Mb.norm_chart o Ω' κ x' d n z M' hz1 hz2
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
    exact (PositivityTheory.HtPt.Ma.regat_loc o Ω' _ y M' _ p' hp).1 _ ((hB c hc _).2
      (isIntegral_algebraMap (x := (⟨_, map_chRing x Ω' c a ha⟩ : chRing o x' c))))
  obtain ⟨f, hf, -⟩ := PositivityTheory.HtPt.Mb.morph o Ω κ x M o Ω' _ y M' (algebraMap Ω Ω') fun p' => by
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
end PositivityTheory.HtPt.Mb.LNormExists.NormEx
