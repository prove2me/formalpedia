-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.SmoothRep.add_one_pow_eq_ringHom_image_add_prime_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:40.672477+00:00
-- url     : https://prove2.me/submissions/81e29a5d-ecbc-451d-a3f8-ae62a071181d

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_closure_ratio
import Theorems.hex_5a.hex_a5.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_eq_top_of_isPushout
import Theorems.hex_7f.hex_99.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_mchart_succ
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_1d.hex_11.Thm_GlobalTheory_Conormal_isAffineOpen_and_isPushout
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.SmoothRep
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MPDict.SmoothRep
theorem _root_.solution : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (c : ∀ k, Bk n k) (W : (MP ℤ m n).Opens), W = mchart c →
    ∀ h : ∀ k, W ≤ blockChart n k (c k),
      IsAffineOpen W ∧ Subring.closure (Set.range (rtOn c W h)) = ⊤
  | 0, n, c, W, hW, h => by
    have e : W = (chart ℤ (n 0) (c 0) : (MP ℤ 0 n).Opens) := by
      rw [hW]
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => Set.mem_iInter.1 hx 0, fun hx => ?_⟩)
      refine Set.mem_iInter.2 fun k => ?_
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hx
    subst e
    refine ⟨isAffineOpen_chart ℤ (n 0) (c 0), ?_⟩
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : Γ(PSpace ℤ (n 0), chart ℤ (n 0) (c 0))) ∈
        Subring.closure (Set.range (ratio ℤ (n 0) (c 0))) := by
      rw [closure_ratio]
      trivial
    refine Subring.closure_mono ?_ hx
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨0, j⟩, (resG_self _ _)⟩
  | m + 1, n, c, W, hW, h => by
    obtain ⟨ha, hc⟩ := solution m (Fin.tail n) (fun k => c k.succ) _ rfl (mchart_le _)
    have H := IsPullback.of_hasPullback (toSpecBase ℤ (n 0)) (mpStr ℤ m (Fin.tail n))
    obtain ⟨h1, h2⟩ := GlobalTheory.Conormal.isAffineOpen_and_isPushout H (U := ⊤) (isAffineOpen_top _) ha
      (isAffineOpen_chart ℤ (n 0) (c 0)) le_top le_top
    obtain rfl := hW.trans (mchart_succ c)
    refine ⟨h1, eq_top_of_isPushout h2 _ (fun x => ?_) (fun x => ?_)⟩
    · have hle : Subring.closure (Set.range (ratio ℤ (n 0) (c 0))) ≤
          (Subring.closure (Set.range (rtOn c _ h))).comap (Scheme.Hom.appLE
            (pullback.fst (toSpecBase ℤ (n 0)) (mpStr ℤ m (Fin.tail n))) (chart ℤ (n 0) (c 0)) _ inf_le_left).hom := by
        rw [Subring.closure_le]
        rintro _ ⟨j, rfl⟩
        exact Subring.subset_closure ⟨⟨0, j⟩, rfl⟩
      exact hle (closure_ratio (n 0) (c 0) ▸ Subring.mem_top x)
    · have hle : Subring.closure (Set.range (rtOn (n := Fin.tail n) (fun k => c k.succ) _ (mchart_le _))) ≤
          (Subring.closure (Set.range (rtOn c _ h))).comap (Scheme.Hom.appLE
            (pullback.snd (toSpecBase ℤ (n 0)) (mpStr ℤ m (Fin.tail n)))
            (mchart (n := Fin.tail n) (fun k => c k.succ)) _ inf_le_right).hom := by
        rw [Subring.closure_le]
        rintro _ ⟨⟨k, j⟩, rfl⟩
        refine Subring.subset_closure ⟨⟨k.succ, j⟩, ?_⟩
        exact (appLE_pullRatio _ _).symm
      exact hle (hc ▸ Subring.mem_top x)
end GlobalTheory.CompanionTheory.MPDict.SmoothRep
