-- Prove2me | solution 1 for StationaryBipMatching.bg_gain_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:42:35.283814+00:00
-- url     : https://prove2.me/submissions/bdd0d52b-464d-489f-8573-5b246a0161c5

import Theorems.hex_cf.hex_bd.Thm_StationaryBipMatching_bg_core
import Theorems.hex_45.hex_df.Thm_StationaryBipMatching_vwhc_ref_mass
import Theorems.hex_0f.hex_a1.Thm_StationaryBipMatching_gain_nonneg
import Theorems.hex_be.hex_3a.Thm_StationaryBipMatching_claim_2_1

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

open StationaryBipMatching DynStochMatching.Reward

theorem solution : ∃ ζ : ℝ, 0 < ζ ∧ ∀ b : ℝ → ℝ, IsBoost b →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ ε, 0 ≤ f ε) ∧ f 0 = 0 ∧
    ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 10 → 0 < ε' → b ε' = 2 * ε →
      ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k),
        M.IsTLPonOptimal x → M.IsVWHC x ε ε' →
        M.gain (rulePolicy M (M.bgRule x ε ε')) ≥
          (((1 - f ε) * (1 - 1 / Real.exp 1 + ζ) : ℝ) : EReal) * M.optOn := by
  obtain ⟨ζ₀, δ, hζ₀, hδ, core⟩ := bg_core
  refine ⟨ζ₀, hζ₀, fun b hb => ?_⟩
  obtain ⟨-, hbm, hb0⟩ := hb
  have hbδ : 0 < b δ := by
    have := hbm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hδ.le) hδ
    rwa [hb0] at this
  set ε₁ := b δ / 2 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have he : 0 < 1 - 1 / Real.exp 1 := by
    have : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := (1:ℝ)) one_ne_zero; linarith
    have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by linarith)]; exact this
    linarith
  refine ⟨fun ε => min 1 (|ε| * (3 + 1 / ε₁)), by fun_prop, fun ε => ?_, by simp, ?_⟩
  · exact le_min zero_le_one (mul_nonneg (abs_nonneg _) (by positivity))
  intro ε ε' hε hε1 hε' hbe m k M x hx hv
  have hab : |ε| = ε := abs_of_pos hε
  simp only [hab]
  by_cases hd : ε' < δ
  · have hg := core m k M x ε ε' hx.1 hε hε1 hε' hd
    have hmass := vwhc_ref_mass M x ε ε' hx hv hε (by linarith)
    have hopt : M.optOn ≤ (M.lpGain x : EReal) :=
      (claim_2_1 M).trans (iSup_le fun y => by exact_mod_cast hx.2 y.1 y.2)
    have hL : 0 ≤ M.lpGain x := by
      unfold Market.lpGain
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (M.reward_nonneg i j) (hx.1.1.2.2.1 i j)
    set c := (1 - min 1 (ε * (3 + 1 / ε₁))) * (1 - 1 / Real.exp 1 + ζ₀) with hc
    have hf1 : 1 - min 1 (ε * (3 + 1 / ε₁)) ≤ (1 - ε) ^ 2 / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      have h3 : 3 * ε ≤ ε * (3 + 1 / ε₁) := by
        have : 0 ≤ ε * (1 / ε₁) := by positivity
        nlinarith
      rcases le_total 1 (ε * (3 + 1 / ε₁)) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hc0 : 0 ≤ c := mul_nonneg (by simp) (by linarith)
    have hreal : c * M.lpGain x ≤ (1 - 1 / Real.exp 1 + ζ₀) * ∑ j, M.onRate j * M.rStar x ε ε' j := by
      calc c * M.lpGain x ≤ (1 - 1 / Real.exp 1 + ζ₀) * ((1 - ε) ^ 2 / (1 + ε) * M.lpGain x) := by
            rw [hc]; nlinarith [mul_le_mul_of_nonneg_right hf1 hL]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by linarith)
    calc ((c : ℝ) : EReal) * M.optOn ≤ ((c : ℝ) : EReal) * (M.lpGain x : EReal) :=
          PosMulMono.mul_le_mul_of_nonneg_left (by exact_mod_cast hc0) hopt
      _ = ((c * M.lpGain x : ℝ) : EReal) := by norm_cast
      _ ≤ _ := (EReal.coe_le_coe_iff.2 hreal).trans hg
  · have hbd : b δ ≤ b ε' := hbm.monotoneOn (Set.mem_Ici.2 hδ.le) (Set.mem_Ici.2 hε'.le) (not_lt.1 hd)
    have hεε : ε₁ ≤ ε := by rw [hε₁]; linarith
    have h1 : 1 ≤ ε * (3 + 1 / ε₁) := by
      have : 1 ≤ ε * (1 / ε₁) := by rw [mul_one_div, le_div_iff₀ hε₁0]; linarith
      nlinarith
    rw [min_eq_left h1, sub_self, zero_mul, EReal.coe_zero, zero_mul]
    exact gain_nonneg M _
