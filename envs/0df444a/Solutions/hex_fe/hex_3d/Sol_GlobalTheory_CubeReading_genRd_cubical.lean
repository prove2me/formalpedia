-- Prove2me | solution 1 for GlobalTheory.CubeReading.genRd_cubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:41:00.741603+00:00
-- url     : https://prove2.me/submissions/dee48c6e-3204-4352-aa9d-251103e7fea3

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancel
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CubicalReadingOneAnalyticFrame
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_CubeReading_psumL_apply
import Theorems.hex_cb.hex_8a.Thm_GlobalTheory_CubeReading_third_difference
import Theorems.hex_c0.hex_00.Thm_GlobalTheory_CubeReading_e_add_period
import Theorems.hex_d9.hex_e6.Thm_GlobalTheory_CubeReading_hol_tri
import Theorems.hex_74.hex_02.Thm_GlobalTheory_CubeReading_tri_psum
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_CubeReading_origin_face
import Theorems.hex_7d.hex_33.Thm_GlobalTheory_CubeReading_tripleColumnPeriodLattice_span_real_top
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_8f.hex_c0.Thm_GlobalTheory_AnValGenRd_exists_chart
import Theorems.hex_e3.hex_be.Thm_GlobalTheory_AnVal_genRd_const
import Theorems.hex_e6.hex_77.Thm_GlobalTheory_FrameUnits_prod_zpow_eq_zpow_sum
import Theorems.hex_dd.hex_fb.Thm_GlobalTheory_FrameUnits_val_eq_one_of_corr
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubeReading
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ}
  (Φ : AnFr A L x0 g)
namespace GlobalTheory.CubeReading
theorem _root_.solution (cub : CubicalStr A L) (x : Fin 3 → Fin g → ℂ) :
    Φ.GenRd (thφ A (x3 A)) thε cub.t (tri Φ x).left (fun I => psumL 3 g I x) 1 := by
  have hp : ∀ (I : thK) (y : Fin 3 → Fin g → ℂ), psumL 3 g I y = ∑ a ∈ I.down, y a :=
    fun I y => psumL_apply I y
  obtain ⟨⟨v, -, hv⟩, -⟩ := genRd_const S A L x0 g Φ (G3 A).left thK (thφ A (x3 A)) thε cub.t cub.2 (3 * g)
    (fun z => (tri Φ (colsEquiv 3 g z)).left)
    (fun I => psumL 3 g I ∘ₗ (colsEquiv 3 g).toLinearMap) (lat3 Φ) (hol_tri Φ)
    (fun z I => by
      show (tri Φ _).left ≫ (psum A (x3 A) I.down).left = _
      rw [← Over.comp_left, tri_psum]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp])
    (tripleColumnPeriodLattice_span_real_top Φ)
    (fun gm hgm => by
      have hcol : ∀ k, colsEquiv 3 g gm k ∈ Φ.lat := fun k =>
        ((AddSubgroup.mem_pi _).1 (AddSubgroup.mem_comap.1 hgm)) k (Set.mem_univ _)
      refine ⟨fun z => ?_, fun I => ?_⟩
      · simp only [map_add, tri, Pi.add_apply, e_add_period Φ _ (hcol _)]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp]
        exact sum_mem fun a _ => hcol a)
    (fun z w => third_difference Φ.Hm (colsEquiv 3 g z) (colsEquiv 3 g w))
  have hj0 : ∃ j, ⊤ ≤ (Φ.e 0).left ⁻¹ᵁ L.L.U j := by
    have hsub : ∀ p q : PrimeSpectrum ℂ, p = q := fun p q =>
      PrimeSpectrum.ext (by rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])
    obtain ⟨i, hi⟩ := exists_chart L.isLB ((Φ.e 0).left.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ))
    refine ⟨i, fun pt _ => ?_⟩
    rw [hsub pt ⟨⊥, Ideal.isPrime_bot⟩]
    exact hi
  obtain ⟨j, hj⟩ := hj0
  have hq0 : (tri Φ (colsEquiv 3 g 0)).left = (lift (Φ.e 0) (Φ.e 0)).left ≫ (faceMap A 0).left := by
    rw [map_zero, origin_face]
  have h0 := hv 0
  rw [hq0] at h0
  have hx : ∀ I : thK, ⊤ ≤ (((lift (Φ.e 0) (Φ.e 0)).left ≫ (faceMap A 0).left) ≫ thφ A (x3 A) I) ⁻¹ᵁ
      L.L.U j := by
    intro I
    rw [h0.1 I]
    simpa only [map_zero] using hj
  have hw : ⊤ ≤ ((lift (Φ.e 0) (Φ.e 0)).left ≫ (faceMap A 0).left) ⁻¹ᵁ
      LB.wchart L.L (thφ A (x3 A)) (fun _ => j) := by
    intro pt hpt
    have hk : ∀ I, pt ∈ (((lift (Φ.e 0) (Φ.e 0)).left ≫ (faceMap A 0).left) ≫ thφ A (x3 A) I) ⁻¹ᵁ
        L.L.U j := fun I => hx I hpt
    exact Set.mem_iInter.2 fun k => hk k
  have h1 := GlobalTheory.FrameUnits.val_eq_one_of_corr L.L (thφ A (x3 A)) thε cub.t (faceMap A 0).left (cub.face 0)
    (lift (Φ.e 0) (Φ.e 0)).left j (fun I => hx I)
  have hsum : ∑ k : thK, thε k = 0 := by
    rfl
  have hne : Φ.fr j 0 ≠ 0 := Φ.fr_ne j 0 hj
  have hv1 : v = 1 := by
    have h2 := h0.2 (fun _ => j) hw
    rw [h1] at h2
    simp only [map_zero] at h2
    rw [GlobalTheory.FrameUnits.prod_zpow_eq_zpow_sum _ hne] at h2
    erw [hsum, zpow_zero, _root_.mul_one] at h2
    exact h2.symm
  have hx' := hv ((colsEquiv 3 g).symm x)
  simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at hx'
  rw [hv1] at hx'
  exact hx'
end GlobalTheory.CubeReading
