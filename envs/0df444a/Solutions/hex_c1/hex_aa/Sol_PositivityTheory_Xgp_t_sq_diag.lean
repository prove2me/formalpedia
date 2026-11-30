-- Prove2me | solution 1 for PositivityTheory.Xgp.t_sq_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:59.713607+00:00
-- url     : https://prove2.me/submissions/fc61482c-16cd-49b1-8d6e-ffc1b5994e0d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
import Theorems.hex_79.hex_cb.Thm_PositivityTheory_Xgp_sq_diag_exists_both
import Theorems.hex_85.hex_2d.Thm_PositivityTheory_Xgp_sq_diag_exists_prop
import Theorems.hex_85.hex_8e.Thm_P2M_PositivityTheory_Xgp_sq_diag___eq_9c57e521c534
import Theorems.hex_c4.hex_83.Thm_P2M_PositivityTheory_Xgp_sq_diag___ne_9b17045cbd8c
import Theorems.hex_4b.hex_2c.Thm_PositivityTheory_Xgp_sq_diag_pull_norm
import Theorems.hex_a7.hex_6e.Thm_PositivityTheory_Xgp_sq_diag_key
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ) (k₀ : K) (xi2 : K → ℤ) (Q : AlgSq P d k₀ xi2) (A : HermLine ι) (A₀ A₁ : HermLine Q.ιW), IsPullHerm (Q.κ 0) (Q.v 0) A A₀ → IsPullHerm (Q.κ 1) (Q.v 1) A A₁ → VertClose Q.Δ ∅ (fun _ => 0) A₀ A₁ := by
  intro K _ ι _ P d k₀ xi2 Q A A₀ A₁ h0 h1
  classical
  have hΔ : Q.Δ.IsPrime := Q.arithΔ.2.1.1
  obtain ⟨i, hi0, hi1⟩ := PositivityTheory.Xgp.sq_diag.exists_both Q hΔ le_rfl Q.arithΔ.2.1.2.2
  have ha0 : ∀ k, A₀.a k = Function.extend (Q.κ 0) A.a 0 k := fun k => congrFun h0.1 k
  have ha1 : ∀ k, A₁.a k = Function.extend (Q.κ 1) A.a 0 k := fun k => congrFun h1.1 k
  have hinj0 := (Q.block 0).1
  have hinj1 := (Q.block 1).1
  have hne := PositivityTheory.Xgp.sq_diag.κ_ne Q

  have hdeg : ∀ k, A₀.a k - A₁.a k =
      (if k = Q.κ 0 k₀ then A.a k₀ else 0) - (if k = Q.κ 1 k₀ then A.a k₀ else 0) := by
    intro k
    rw [ha0, ha1]
    by_cases hk0 : k = Q.κ 0 k₀
    · subst hk0
      rw [hinj0.extend_apply, Function.extend_apply', if_pos rfl, if_neg hne]
      · simp
      · rintro ⟨a, ha⟩
        by_cases hak : a = k₀
        · subst hak
          exact hne ha.symm
        · rw [← PositivityTheory.Xgp.sq_diag.κ_eq Q a hak] at ha
          exact hak (hinj0 ha)
    · by_cases hk1 : k = Q.κ 1 k₀
      · subst hk1
        rw [hinj1.extend_apply, Function.extend_apply', if_neg hk0, if_pos rfl]
        · simp
        · rintro ⟨a, ha⟩
          exact Q.new ⟨a, ha⟩
      · rw [if_neg hk0, if_neg hk1]
        rcases Q.all k with ⟨a, rfl⟩ | h
        · have hak : a ≠ k₀ := fun h => hk0 (by rw [h])
          rw [hinj0.extend_apply, PositivityTheory.Xgp.sq_diag.κ_eq Q a hak, hinj1.extend_apply]
          simp
        · exact absurd h hk1

  have hnorm : ∀ z ∈ mcPts Q.Δ, ∃ c : ℂ, c ≠ 0 ∧ z (Q.v 1 ⟨k₀, i⟩) = c * z (Q.v 0 ⟨k₀, i⟩) ∧
      A₁.h z = ‖c‖ ^ (A.a k₀) * A₀.h z := by
    intro z hz
    obtain ⟨c, hc, hk⟩ := PositivityTheory.Xgp.sq_diag.exists_prop Q hz
    refine ⟨c, hc, hk i, ?_⟩
    rw [h0.2, h1.2]
    exact PositivityTheory.Xgp.sq_diag.pull_norm Q A hc hk
  rcases le_or_gt 0 (A.a k₀) with hm | hm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    refine PositivityTheory.Xgp.sq_diag.key Q n i hi0 hi1 A₀ A₁ (fun k => by rw [hdeg k, hn] <;> split_ifs <;> simp) fun z hz => ?_
    obtain ⟨c, hc, hzc, hh⟩ := hnorm z hz
    rw [hh, hzc, hn, zpow_natCast, norm_mul, mul_pow]
    ring
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hm.le
    refine (PositivityTheory.Xgp.sq_diag.key Q n i hi0 hi1 A₁ A₀ (fun k => ?_) fun z hz => ?_).symm
    · rw [show A₁.a k - A₀.a k = -(A₀.a k - A₁.a k) by ring, hdeg k, hn]
      split_ifs <;> ring
    · obtain ⟨c, hc, hzc, hh⟩ := hnorm z hz
      rw [hh, hzc, hn, zpow_neg, zpow_natCast, norm_mul, mul_pow]
      have hc' : ‖c‖ ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
      field_simp
end PositivityTheory.Xgp
