-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_pow_frobTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:37:04.178823+00:00
-- url     : https://prove2.me/submissions/c24ecb90-d2ac-4c93-bf10-7004a1c9c15f

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_d4.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_sum_pow
import Theorems.hex_22.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_coeff_frobTw
import Theorems.hex_a9.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_divl_smul
import Theorems.hex_6f.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_smul_divl
import Theorems.hex_fd.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_divl_le
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
private theorem monomial_pow_lemma_9 (ν : σ →₀ ℕ) (c : C) (k : ℕ) :
    (MvPowerSeries.monomial ν c) ^ k = MvPowerSeries.monomial (k • ν) (c ^ k) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_one]
  | succ k ih => rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, succ_nsmul, pow_succ]
private theorem intS_monomial_lemma_10 {ν : σ →₀ ℕ} {c : C} (hc : V.Ge 0 c) :
    IntS V (MvPowerSeries.monomial ν c) := by
  intro μ
  rw [MvPowerSeries.coeff_monomial]
  split_ifs
  · exact hc
  · unfold VF.Ge
    rw [AddValuation.map_zero]
    exact le_top
end MaximalIdealCongruence
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution [Finite σ] {f : MvPowerSeries σ C} (hf : IntS V f) : MMS V (f ^ V.l - frobTw V.l f) := by
  classical
  intro μ
  set S : Finset (σ →₀ ℕ) := Finset.Iic μ with hS
  set P : MvPowerSeries σ C := ∑ ν ∈ S, MvPowerSeries.monomial ν (MvPowerSeries.coeff ν f) with hP
  have hcoeffP : ∀ ν, MvPowerSeries.coeff ν P = if ν ∈ S then MvPowerSeries.coeff ν f else 0 := by
    intro ν
    rw [hP, map_sum]
    simp only [MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hlow : ∀ ν, ν ≤ μ → MvPowerSeries.coeff ν (f - P) = 0 := by
    intro ν hν
    rw [map_sub, hcoeffP, if_pos (Finset.mem_Iic.2 hν)]
    exact sub_self _
  have h1 : MvPowerSeries.coeff μ (f ^ V.l) = MvPowerSeries.coeff μ (P ^ V.l) := by
    obtain ⟨Q, hQ⟩ := sub_dvd_pow_sub_pow f P V.l
    have h2 : MvPowerSeries.coeff μ (f ^ V.l - P ^ V.l) = 0 := by
      rw [hQ, MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      first
        | rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        | rw [Finset.mem_antidiagonal] at hp
        | simp only [Finset.mem_antidiagonal] at hp
      rw [hlow p.1 (by rw [← hp]; exact le_self_add), zero_mul]
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have h3 : MvPowerSeries.coeff μ (frobTw V.l f) = MvPowerSeries.coeff μ (frobTw V.l P) := by
    rw [coeff_frobTw, coeff_frobTw]
    split_ifs
    · rw [hcoeffP, if_pos (Finset.mem_Iic.2 (divl_le _ _))]
    · rfl
  have h4 : frobTw V.l P = ∑ ν ∈ S, (MvPowerSeries.monomial ν (MvPowerSeries.coeff ν f)) ^ V.l := by
    ext μ'
    rw [coeff_frobTw]
    simp only [hP, map_sum, monomial_pow_lemma_9, MvPowerSeries.coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_ite_eq]
      have e : ∀ ν : σ →₀ ℕ, (μ' = V.l • ν) ↔ (ν = μ'.mapRange (fun n => n / V.l) (Nat.zero_div V.l)) := by
        intro ν
        constructor
        · rintro rfl
          exact (divl_smul V.l_prime.pos ν).symm
        · rintro rfl
          exact (smul_divl hd).symm
      simp only [e]
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp [zero_pow V.l_prime.ne_zero]
    · symm
      apply Finset.sum_eq_zero
      intro ν _
      rw [if_neg]
      rintro rfl
      apply hd
      intro s
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
  have h5 : MMS V (P ^ V.l - ∑ ν ∈ S, (MvPowerSeries.monomial ν (MvPowerSeries.coeff ν f)) ^ V.l) :=
    mms_sum_pow S _ (fun ν _ => intS_monomial_lemma_10 (hf ν))
  have h6 := h5 μ
  rw [map_sub] at h6 ⊢
  rw [h1, h3, h4]
  exact h6
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
