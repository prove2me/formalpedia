-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.propFTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:51:22.002697+00:00
-- url     : https://prove2.me/submissions/e0db9e91-bc67-46ba-b5ae-331e0576c8d2

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_a4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaTermLogDegreeBoundStatement
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_83.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootFlatPushforwardGeoFunStatement
import Definitions.hex_ee.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBoundStatement
import Definitions.hex_c5.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHolds
import Theorems.hex_c8.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_propFTopE_spec
import Theorems.hex_27.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_hB_bound
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_T_root_flat_pushforward_geoFun
import Theorems.hex_93.hex_97.Thm_GlobalTheory_T_sum_log_prime_div_pred_bound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : PropFTop := by
  intro hPI hML hDS Ψ _ _ N T II frob rd Lval hII hConv hProp hP6 hrd hbad hNear
  classical
  choose R hR using hNear
  let good : ℕ → Finset ℕ := fun B => (Finset.Ioc 2 B).filter (fun p => p.Prime ∧ p ∉ T.bad)
  refine ⟨fun B c τ => (R c τ).ht - ∑ p ∈ good B, propFTopE T frob p τ * Real.log p, ?_, ?_⟩
  · intro B hB c τ Q hQ
    have hN : 1 ≤ N := by have := T.j_pos; have := T.j_lt; omega
    have hQ' : Q.IsHomogeneous (dimFl Ψ N + 1 - 1) := by rwa [Nat.add_sub_cancel]
    have h6 := hP6 2 B le_rfl hB c τ 1 le_rfl hN Q hQ'
    have hroot := GlobalTheory.T.root_flat_pushforward_geoFun hPI hML hDS Ψ N (T.M 2 c) II τ (R c τ) Q hII (hConv 2 c) hQ
    have hgeo := hProp.2.1 2 c Q
    have hd : ∀ p ∈ good B, deltaTerm T.j p τ (frob p τ) 1 Q = propFTopE T frob p τ * Real.log p * degFl Q :=
      fun p hp => (propFTopE_spec T frob p τ (Finset.mem_filter.mp hp).2.1.two_le).2 Q
    have h2 : T.PPc II 2 c (pk τ 1 * Q) = (R c τ).ht * (T.vol c * degFl Q) := by
      simp only [RootTower.PPc]; rw [hroot, hgeo]
    rw [Finset.sum_congr rfl hd] at h6
    rw [sub_mul, Finset.sum_mul]
    rw [h2] at h6
    rw [← Finset.sum_mul] at h6 ⊢
    change _ = _ + T.vol c * ((∑ p ∈ good B, propFTopE T frob p τ * Real.log p) * degFl Q) at h6
    linarith [h6]
  · intro B hB hcard c τ
    obtain ⟨hrec, d, v, hrec_le, hEq, hdv, hvsum⟩ := hR c τ
    have hdisj : Disjoint T.bad (good B) :=
      Finset.disjoint_left.mpr fun p hp hg => (Finset.mem_filter.mp hg).2.2 hp
    let d' : ℕ → ℝ := fun p => if p ∈ T.bad then d p else -(propFTopE T frob p τ * Real.log p)
    let v' : ℕ → ℝ := fun p => if p ∈ T.bad then v p else 0
    have hsb : ∑ p ∈ T.bad, d' p = ∑ p ∈ T.bad, d p :=
      Finset.sum_congr rfl fun p hp => by simp [d', hp]
    have hsg : ∑ p ∈ good B, d' p = -∑ p ∈ good B, propFTopE T frob p τ * Real.log p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by
        simp [d', Finset.disjoint_right.mp hdisj hp]
    have hvb : ∑ p ∈ T.bad ∪ good B, v' p * Real.log p = ∑ p ∈ T.bad, v p * Real.log p := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ p ∈ T.bad, v' p * Real.log p = ∑ p ∈ T.bad, v p * Real.log p :=
        Finset.sum_congr rfl fun p hp => by simp [v', hp]
      have h2 : ∑ p ∈ good B, v' p * Real.log p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [v', Finset.disjoint_right.mp hdisj hp]
      rw [h1, h2, add_zero]
    have hS : ∀ p ∈ T.bad ∪ good B, p.Prime ∧ (p ≤ B ∨ p ∈ T.bad) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ⟨hbad p hp, Or.inr hp⟩
      · have := Finset.mem_filter.mp hp
        exact ⟨this.2.1, Or.inl (Finset.mem_Ioc.mp this.1).2⟩
    have hB3 : 3 ≤ B := by omega
    have hlrd : 0 ≤ Real.log rd := Real.log_nonneg hrd
    have hmain := hB_bound N T.j B (T.bad ∪ good B) d' v' (Real.log rd) Lval hrec
      ((R c τ).ht - ∑ p ∈ good B, propFTopE T frob p τ * Real.log p) T.j_lt.le hB3 hlrd hrec_le
      (by rw [Finset.sum_union hdisj, hsb, hsg, hEq]; ring)
      (fun p hp => (hS p hp).1)
      (fun p hp => by
        by_cases hb : p ∈ T.bad
        · simp only [v', hb, if_true]; exact (hdv p hb).1
        · simp [v', hb])
      (fun p hp => by
        have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        by_cases hb : p ∈ T.bad
        · simp only [d', v', hb, if_true]
          refine (hdv p hb).2.trans (le_of_eq ?_)
          ring
        · simp only [d', v', hb, if_false, mul_zero, add_zero, abs_neg, abs_mul, abs_of_nonneg hlog]
          exact mul_le_mul_of_nonneg_right
            (propFTopE_spec T frob p τ (hS p hp).1.two_le).1 hlog)
      (by rw [hvb]; exact hvsum)
      (GlobalTheory.T.sum_log_prime_div_pred_bound B T.bad (T.bad ∪ good B) hB hcard hS)
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hrdpos : (0 : ℝ) < rd := by linarith
    simp only [bigLam]
    rw [Real.log_mul hBpos.ne' hrdpos.ne']
    simpa [add_assoc] using hmain
end GlobalTheory.CompanionTheory.Ar.Flat
