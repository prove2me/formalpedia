-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T18:38:05.400532+00:00
-- url     : https://prove2.me/submissions/c7355935-436b-4e69-96ce-84919b15ce16

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_f2.hex_e5.Def_SampQueryLB_WarmSLC_Measurement
import Theorems.hex_0b.hex_b8.Thm_SampQueryLB_WarmSLC_lemma_4_5
import Theorems.hex_99.hex_b0.Thm_SampQueryLB_WarmSLC_lemma_5_9
import Theorems.hex_24.hex_5f.Thm_SampQueryLB_WarmSLC_corollary_5_6
import Theorems.hex_f8.hex_c1.Thm_SampQueryLB_WarmSLC_theorem_6
import Theorems.hex_d6.hex_b4.Thm_SampQueryLB_WarmSLC_lemma_5_3

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Chosen
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Rec.Errors
  P2M.SampQueryLB.Gauss.Record
  P2M.SampQueryLB.Beta
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Family.Smooth
  P2M.SampQueryLB.Gate.Cuts
  P2M.SampQueryLB.Degs
  P2M.SampQueryLB.Basics
  P2M.SampQueryLB.Rec.Alg
  P2M.SampQueryLB.Tensor.Psi
  P2M.SampQueryLB.Family.Covariance
  P2M.SampQueryLB.Rec.Geom
  P2M.SampQueryLB.Prop42.Grad
  P2M.SampQueryLB.Rec.Shift
  P2M.SampQueryLB.Rec.Profile
  P2M.SampQueryLB.Rec.TwoRates
  P2M.SampQueryLB.Rec.TwoQueries
  P2M.SampQueryLB.Rec.FieldFact
  P2M.SampQueryLB.Gate.Smooth
  P2M.SampQueryLB.Gate.Prefix
  P2M.SampQueryLB.Gauss.Split
  P2M.SampQueryLB.Gauss.Glue
  P2M.SampQueryLB.Rec.Blocks
  P2M.SampQueryLB.Rec.Active
  P2M.SampQueryLB.Rec.Prefix
  P2M.SampQueryLB.Rec.Sim
  P2M.SampQueryLB.Gate.Struct
  P2M.SampQueryLB.Rec.Meas
  P2M.SampQueryLB.Rec.Process
  P2M.SampQueryLB.Rec.Graph
  P2M.SampQueryLB.Rec.Far
  P2M.SampQueryLB.Rec.Cover
  P2M.SampQueryLB.Rec.Induct
  P2M.SampQueryLB.Warm.Run
  P2M.SampQueryLB.Rec.FromWarm
  P2M.SampQueryLB.Lemma73
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Chosen ====================

section

/-!
# Combining statements that hold for chosen constants

`ForChosenConstants P` says that `P` holds for all sufficiently extreme absolute constants
`C_f`, `C_g`, `η_*`, `λ_*`, in the order of the proof of Proposition 4.2 of Zhou, Suzuki,
arXiv:2611.05813. Such statements are closed under conjunction, and under implications that may
use the standing bounds `C_f > 0`, `C_g ≥ 1`, `0 < η_* ≤ 1`, `0 < λ_* ≤ 1/2`.
-/

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `ForChosenConstants` is monotone, with the standing bounds on the constants available. -/
lemma forChosenConstants_mono {P Q : Consts → Prop}
    (h : ∀ c : Consts, 0 < c.Cf → 1 ≤ c.Cg → 0 < c.eta → c.eta ≤ 1 → 0 < c.lam →
      c.lam ≤ 1 / 2 → P c → Q c)
    (hP : ForChosenConstants P) : ForChosenConstants Q := by
  obtain ⟨Cf0, hCf⟩ := hP
  refine ⟨Cf0, fun Cf hCf0 hCf1 => ?_⟩
  obtain ⟨Cg0, hCg⟩ := hCf Cf hCf0 hCf1
  refine ⟨Cg0, fun Cg hCg1 hCg0 => ?_⟩
  obtain ⟨eta0, heta0, lam0, hlam0, hall⟩ := hCg Cg hCg1 hCg0
  refine ⟨eta0, heta0, lam0, hlam0, fun eta lam h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  exact h ⟨Cf, Cg, eta, lam⟩ hCf0 hCg1 h1 h2 h4 h5 (hall eta lam h1 h2 h3 h4 h5 h6 h7)

/-- `ForChosenConstants` is closed under conjunction. -/
lemma forChosenConstants_and {P Q : Consts → Prop} (hP : ForChosenConstants P)
    (hQ : ForChosenConstants Q) : ForChosenConstants fun c => P c ∧ Q c := by
  obtain ⟨CfP, hP⟩ := hP
  obtain ⟨CfQ, hQ⟩ := hQ
  refine ⟨max CfP CfQ, fun Cf hCf0 hCf => ?_⟩
  obtain ⟨CgP, hP⟩ := hP Cf hCf0 (le_trans (le_max_left _ _) hCf)
  obtain ⟨CgQ, hQ⟩ := hQ Cf hCf0 (le_trans (le_max_right _ _) hCf)
  refine ⟨max CgP CgQ, fun Cg hCg1 hCg => ?_⟩
  obtain ⟨eP, heP, lP, hlP, hP⟩ := hP Cg hCg1 (le_trans (le_max_left _ _) hCg)
  obtain ⟨eQ, heQ, lQ, hlQ, hQ⟩ := hQ Cg hCg1 (le_trans (le_max_right _ _) hCg)
  refine ⟨min eP eQ, lt_min heP heQ, min lP lQ, lt_min hlP hlQ,
    fun eta lam h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  exact ⟨hP eta lam h1 h2 (le_trans h3 (min_le_left _ _)) h4 h5 (le_trans h6 (min_le_left _ _)) h7,
    hQ eta lam h1 h2 (le_trans h3 (min_le_right _ _)) h4 h5 (le_trans h6 (min_le_right _ _)) h7⟩

/-- A statement that holds for all sufficiently extreme constants holds for some constants. -/
lemma forChosenConstants_exists {P : Consts → Prop} (h : ForChosenConstants P) :
    ∃ c : Consts, P c := by
  obtain ⟨Cf0, hCf⟩ := h
  obtain ⟨Cg0, hCg⟩ := hCf (max Cf0 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨eta0, heta0, lam0, hlam0, hall⟩ := hCg (max Cg0 1) (le_max_right _ _) (le_max_left _ _)
  have h1 : min eta0 1 ≤ 1 := min_le_right _ _
  have h2 : min lam0 (1 / 4) ≤ (1 / 4 : ℝ) := min_le_right _ _
  have h3 : 0 < min eta0 1 := lt_min heta0 one_pos
  have h4 : 0 < min lam0 (1 / 4 : ℝ) := lt_min hlam0 (by norm_num)
  refine ⟨⟨max Cf0 1, max Cg0 1, min eta0 1, min lam0 (1 / 4)⟩,
    hall _ _ h3 h1 (min_le_left _ _) h4 (h2.trans (by norm_num)) (min_le_left _ _) ?_⟩
  nlinarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Params ====================

section

/-!
# Asymptotics of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1 and (61): `h = ⌊(log n)^{1/3}/32⌋`, `Q = 2^{h+1}`,
`P = Q^64`, `K = Q^74`. Everything is expressed through `t_n = (log n)^{1/3}`, which tends to
infinity: `exp(t/64) ≤ Q ≤ exp(t/32 + 1)` and `n^ε = exp(ε t³)`. Hence `h → ∞`, every fixed power
of `Q` is `n^{o(1)}`, so is `Q^{a(h+1)}`, and `Q` dominates every multiple of `log n`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `t_n = (log n)^{1/3}`. -/
def tt (n : ℕ) : ℝ := Real.log n ^ ((1 : ℝ) / 3)

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _

lemma tt_pow_three (n : ℕ) : tt n ^ 3 = Real.log n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
  norm_num

lemma tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma hh_eq (n : ℕ) : hh n = ⌊tt n / 32⌋₊ := rfl

lemma hh_le (n : ℕ) : (hh n : ℝ) ≤ tt n / 32 := by
  rw [hh_eq]
  exact Nat.floor_le (div_nonneg (tt_nonneg n) (by norm_num))

lemma lt_hh_add_one (n : ℕ) : tt n / 32 < (hh n : ℝ) + 1 := by
  rw [hh_eq]
  exact Nat.lt_floor_add_one _

lemma QQ_cast (n : ℕ) : (QQ n : ℝ) = 2 ^ (hh n + 1) := by simp [QQ]

lemma two_le_QQ (n : ℕ) : 2 ≤ QQ n := by
  unfold QQ
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (hh n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma QQ_pos (n : ℕ) : 0 < QQ n := lt_of_lt_of_le (by norm_num) (two_le_QQ n)

lemma hh_succ_le_QQ (n : ℕ) : hh n + 1 ≤ QQ n := by
  unfold QQ
  exact Nat.lt_two_pow_self.le

lemma two_pow_le_QQ {N n : ℕ} (h : N ≤ hh n) : 2 ^ (N + 1) ≤ QQ n := by
  unfold QQ
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- `Q ≤ exp(t/32 + 1)`. -/
lemma QQ_le_exp (n : ℕ) : (QQ n : ℝ) ≤ Real.exp (tt n / 32 + 1) := by
  rw [QQ_cast]
  calc (2 : ℝ) ^ (hh n + 1) ≤ Real.exp 1 ^ (hh n + 1) :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = Real.exp (((hh n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (tt n / 32 + 1) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [hh_le n]

/-- `exp(t/64) ≤ Q`. -/
lemma exp_le_QQ (n : ℕ) : Real.exp (tt n / 64) ≤ QQ n := by
  rw [QQ_cast]
  calc Real.exp (tt n / 64) ≤ Real.exp (((hh n + 1 : ℕ) : ℝ) * (1 / 2)) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [lt_hh_add_one n]
    _ = Real.exp (1 / 2) ^ (hh n + 1) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (hh n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- `n^ε = exp(ε t³)`. -/
lemma rpow_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (n : ℝ) ^ ε = Real.exp (ε * tt n ^ 3) := by
  rw [tt_pow_three, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- `h → ∞`. -/
lemma eventually_le_hh (N : ℕ) : ∀ᶠ n in atTop, N ≤ hh n := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (32 * (N : ℝ))] with n hn
  rw [hh_eq]
  apply Nat.le_floor
  linarith

/-- Every fixed power of `Q` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ a ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (2 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 2 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ a ≤ Real.exp (tt n / 32 + 1) ^ a :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp ((a : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        have h1 : (a : ℝ) * (tt n / 32 + 1) ≤ 2 * a * tt n := by nlinarith
        have h2 : 2 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 2 * (a : ℝ) * tt n ≤ ε * tt n * tt n :=
          mul_le_mul_of_nonneg_right h2 (tt_nonneg n)
        have h4 : 0 ≤ ε * tt n ^ 2 * (tt n - 1) :=
          mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sub_nonneg.2 ht1)
        nlinarith

/-- `Q^{a(h+1)}` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_hh_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (4 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 4 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hh1 : (hh n : ℝ) + 1 ≤ 2 * tt n := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ Real.exp (tt n / 32 + 1) ^ (a * (hh n + 1)) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((a * (hh n + 1) : ℕ) : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h0 : tt n / 32 + 1 ≤ 2 * tt n := by linarith
        have h1 : (a : ℝ) * ((hh n : ℝ) + 1) * (tt n / 32 + 1) ≤ a * (2 * tt n) * (2 * tt n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh1 ha) h0 (by linarith)
            (by positivity)
        have h2 : 4 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 4 * (a : ℝ) * tt n ^ 2 ≤ ε * tt n * tt n ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        nlinarith

/-- `Q` dominates every multiple of `log n`. -/
lemma eventually_mul_log_le_QQ (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (QQ n : ℝ) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 0 (256 ^ 4 * C))] with n ht
  have ht0 : 0 ≤ tt n := tt_nonneg n
  have ht2 : 256 ^ 4 * C ≤ tt n := le_trans (le_max_right _ _) ht
  have h1 : tt n / 256 + 1 ≤ Real.exp (tt n / 256) := Real.add_one_le_exp _
  have h2 : (tt n / 256) ^ 4 ≤ Real.exp (tt n / 256) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : Real.exp (tt n / 256) ^ 4 = Real.exp (tt n / 64) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := by
    have h5 : C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by positivity)
    calc C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 := h5
      _ = (tt n / 256) ^ 4 := by ring
  rw [← tt_pow_three]
  calc C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := h4
    _ ≤ Real.exp (tt n / 64) := by rw [← h3]; exact h2
    _ ≤ QQ n := exp_le_QQ n

end

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Rec.Errors ====================

section

/-!
# The error sequence of the prefix induction

Zhou, Suzuki, arXiv:2611.05813, §5.4.1 and the proof of Lemma 5.9 (iii) (pp. 44–45): with
`ζ = e^{-Q²} n^{-300}` and `δ = (3/2) ζ M`, the errors are

`e_0 = ζ`, `e_i = ζ + 2^Q (e_{i−1} + δ)`,

the factor `2^Q` being the number of candidate simulations. Solving the recursion,
`e_i ≤ 2 (1 + M) 2^{Q i} ζ`, and with `M ≤ n²` and `2^{Q h} ≤ e^{Q²/2}` (as `h ≤ Q/2`),
`e_h ≤ n^{-10}` for `n ≥ 2`.
-/

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC

/-- The error sequence `e_i` with the factor `2^Q`. -/
noncomputable def eR (n : ℕ) : ℕ → ℝ
  | 0 => zetaP n
  | i + 1 => zetaP n + 2 ^ QQ n * (eR n i + deltaP n)

lemma zetaP_nonneg (n : ℕ) : 0 ≤ zetaP n := by
  unfold zetaP
  positivity

lemma deltaP_nonneg (n : ℕ) : 0 ≤ deltaP n := by
  unfold deltaP
  have := zetaP_nonneg n
  positivity

lemma eR_nonneg (n : ℕ) : ∀ i : ℕ, 0 ≤ eR n i
  | 0 => zetaP_nonneg n
  | i + 1 => by
      have h1 := eR_nonneg n i
      have h2 := deltaP_nonneg n
      have h3 := zetaP_nonneg n
      show 0 ≤ zetaP n + 2 ^ QQ n * (eR n i + deltaP n)
      positivity

lemma zetaP_le_eR (n : ℕ) : ∀ i : ℕ, zetaP n ≤ eR n i
  | 0 => le_rfl
  | i + 1 => by
      have h1 := eR_nonneg n i
      have h2 := deltaP_nonneg n
      show zetaP n ≤ zetaP n + 2 ^ QQ n * (eR n i + deltaP n)
      have : (0 : ℝ) ≤ 2 ^ QQ n * (eR n i + deltaP n) := by positivity
      linarith

/-- The solved recursion. -/
lemma eR_le (n : ℕ) : ∀ i : ℕ,
    eR n i ≤ ((2 : ℝ) ^ QQ n) ^ i * (2 + 2 * (MP n : ℝ)) * zetaP n -
      (1 + 2 * (MP n : ℝ)) * zetaP n
  | 0 => by
      show zetaP n ≤ _
      rw [pow_zero, one_mul]
      have := zetaP_nonneg n
      nlinarith
  | i + 1 => by
      have ih := eR_le n i
      have hζ := zetaP_nonneg n
      have hM : (0 : ℝ) ≤ MP n := Nat.cast_nonneg _
      have ha : (4 : ℝ) ≤ 2 ^ QQ n := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ QQ n := pow_le_pow_right₀ (by norm_num) (two_le_QQ n)
      obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 2 ^ QQ n := ⟨_, rfl⟩
      rw [← hadef] at ih ha ⊢
      show zetaP n + 2 ^ QQ n * (eR n i + deltaP n) ≤ _
      rw [← hadef]
      have hδ : deltaP n = 3 / 2 * zetaP n * MP n := rfl
      rw [hδ, pow_succ]
      have h1 : a * eR n i ≤ a * (a ^ i * (2 + 2 * (MP n : ℝ)) * zetaP n -
          (1 + 2 * (MP n : ℝ)) * zetaP n) := mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : 0 ≤ ((a - 2) + (MP n : ℝ) * (a / 2 - 2)) * zetaP n :=
        mul_nonneg (add_nonneg (by linarith) (mul_nonneg hM (by linarith))) hζ
      nlinarith

/-- `2^{Q h} ≤ e^{Q²/2}`. -/
lemma two_pow_le_exp (n : ℕ) :
    ((2 : ℝ) ^ QQ n) ^ hh n ≤ Real.exp ((QQ n : ℝ) ^ 2 / 2) := by
  have hhQ : (hh n : ℝ) ≤ (QQ n : ℝ) / 2 := by
    have h1 : hh n < 2 ^ hh n := Nat.lt_two_pow_self
    have h2 : QQ n = 2 * 2 ^ hh n := by
      unfold QQ
      rw [pow_succ, mul_comm]
    have h3 : (QQ n : ℝ) = 2 * (2 : ℝ) ^ hh n := by
      rw [h2]
      push_cast
      rfl
    have h4 : (hh n : ℝ) ≤ (2 : ℝ) ^ hh n := by exact_mod_cast h1.le
    rw [h3]
    linarith
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have e : ((2 : ℝ) ^ QQ n) ^ hh n = Real.exp (((QQ n * hh n : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), pow_mul]
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have hQ0 : (0 : ℝ) ≤ QQ n := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ hh n := Nat.cast_nonneg _
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast
  calc (QQ n : ℝ) * (hh n : ℝ) * Real.log 2 ≤ (QQ n : ℝ) * (hh n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (QQ n : ℝ) * ((QQ n : ℝ) / 2) * 1 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhQ hQ0) (by norm_num)
    _ = (QQ n : ℝ) ^ 2 / 2 := by ring

/-- **`e_h ≤ n^{-10}`.** -/
theorem eR_final {n : ℕ} (hn : 2 ≤ n) (hM : MP n ≤ n ^ 2) :
    eR n (hh n) ≤ ((n : ℝ) ^ 10)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMr : (MP n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ MP n := Nat.cast_nonneg _
  have hζ := zetaP_nonneg n
  have h1 := eR_le n (hh n)
  have h2 := two_pow_le_exp n
  have h3 : eR n (hh n) ≤ Real.exp ((QQ n : ℝ) ^ 2 / 2) * (2 + 2 * (n : ℝ) ^ 2) * zetaP n := by
    have h4 : ((2 : ℝ) ^ QQ n) ^ hh n * (2 + 2 * (MP n : ℝ)) * zetaP n ≤
        Real.exp ((QQ n : ℝ) ^ 2 / 2) * (2 + 2 * (n : ℝ) ^ 2) * zetaP n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul h2 (by linarith) (by positivity) (Real.exp_pos _).le) hζ
    have h5 : 0 ≤ (1 + 2 * (MP n : ℝ)) * zetaP n := by positivity
    linarith
  refine h3.trans ?_
  have hexp : Real.exp ((QQ n : ℝ) ^ 2 / 2) * Real.exp (-((QQ n : ℝ) ^ 2)) ≤ 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ (QQ n : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hpow : (4 : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 300 := by
    have h288 : (4 : ℝ) ≤ (n : ℝ) ^ 288 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 288 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ 288 := pow_le_pow_left₀ (by norm_num) hn2 288
    calc (4 : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 10 = 4 * (n : ℝ) ^ 12 := by ring
      _ ≤ (n : ℝ) ^ 288 * (n : ℝ) ^ 12 := mul_le_mul_of_nonneg_right h288 (by positivity)
      _ = (n : ℝ) ^ 300 := by ring
  have hp300 : (0 : ℝ) < (n : ℝ) ^ 300 := by positivity
  have hp10 : (0 : ℝ) < (n : ℝ) ^ 10 := by positivity
  unfold zetaP
  calc Real.exp ((QQ n : ℝ) ^ 2 / 2) * (2 + 2 * (n : ℝ) ^ 2) *
        (Real.exp (-((QQ n : ℝ) ^ 2)) * ((n : ℝ) ^ 300)⁻¹)
      = (Real.exp ((QQ n : ℝ) ^ 2 / 2) * Real.exp (-((QQ n : ℝ) ^ 2))) *
          ((2 + 2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 300)⁻¹) := by ring
    _ ≤ 1 * ((2 + 2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 300)⁻¹) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ ((n : ℝ) ^ 10)⁻¹ := by
        rw [one_mul, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp300 hp10]
        have h6 : 2 + 2 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have h7 : (2 + 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ 10 ≤ 4 * (n : ℝ) ^ 2 * (n : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_right h6 hp10.le
        linarith

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Gauss.Record ====================

section

/-!
# The record of a measurement process as a Borel map

Zhou, Suzuki, arXiv:2611.05813, Section 3.3: the full record `(Z_1, ..., Z_q)` of an adaptive
measurement process is a Borel function of the seed and of the two hidden vectors
(`measurable_record`), so the laws of the transcript in the shared and in the independent model
are given by iterated integrals of indicator functions (`shLaw_apply`, `indLaw_apply`).
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-! ## Measurability of the record -/

lemma measurable_step (P : MeasProcess E O q m) :
    Measurable fun p : (O × E × E) × Rec q m => P.step p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun b => ?_
  unfold MeasProcess.step
  have hz : Measurable fun p : (O × E × E) × Rec q m => ((p.1.1, p.2) : O × Rec q m) :=
    (measurable_fst.fst).prodMk measurable_snd
  have hlab : Measurable fun p : (O × E × E) × Rec q m => P.label k (p.1.1, p.2) :=
    (P.label_measurable k).comp hz
  have hbat : Measurable fun p : (O × E × E) × Rec q m => P.batch k (p.1.1, p.2) b :=
    (measurable_pi_apply b).comp ((P.batch_measurable k).comp hz)
  refine Measurable.ite (measurableSet_eq_fun hlab measurable_const) ?_ ?_
  · exact (measurable_fst.snd.fst).inner hbat
  · exact (measurable_fst.snd.snd).inner hbat

lemma measurable_iterate_step (P : MeasProcess E O q m) (n : ℕ) :
    Measurable fun p : O × E × E => (P.step p.1 p.2.1 p.2.2)^[n] 0 := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact measurable_const
  | succ n ih =>
    have h : (fun p : O × E × E => (P.step p.1 p.2.1 p.2.2)^[n + 1] 0) =
        fun p => P.step p.1 p.2.1 p.2.2 ((P.step p.1 p.2.1 p.2.2)^[n] 0) := by
      funext p
      rw [Function.iterate_succ_apply']
    rw [h]
    exact (measurable_step P).comp (measurable_id.prodMk ih)

/-- The record is jointly measurable in the seed and the two hidden vectors. -/
lemma measurable_record (P : MeasProcess E O q m) :
    Measurable fun p : O × E × E => P.record p.1 p.2.1 p.2.2 :=
  measurable_iterate_step P q

lemma shLaw_apply (P : MeasProcess E O q m) (μO : Measure O) [IsProbabilityMeasure μO]
    {A : Set (O × Rec q m)} (hA : MeasurableSet A) :
    P.shLaw μO A = ∫⁻ ω, ∫⁻ G, A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G G)
      ∂(stdGaussian E) ∂μO := by
  have hg : Measurable fun p : O × E => ((p.1, P.record p.1 p.2 p.2) : O × Rec q m) :=
    measurable_fst.prodMk
      ((measurable_record P).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
  have hind : Measurable (A.indicator (1 : O × Rec q m → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA]
  unfold MeasProcess.shLaw
  rw [lintegral_map hind hg]
  exact lintegral_prod
    (fun p : O × E => A.indicator (1 : O × Rec q m → ℝ≥0∞) (p.1, P.record p.1 p.2 p.2))
    (hind.comp hg).aemeasurable

lemma indLaw_apply (P : MeasProcess E O q m) (μO : Measure O) [IsProbabilityMeasure μO]
    {A : Set (O × Rec q m)} (hA : MeasurableSet A) :
    P.indLaw μO A = ∫⁻ ω, ∫⁻ G : E × E,
      A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G.1 G.2)
        ∂((stdGaussian E).prod (stdGaussian E)) ∂μO := by
  have hg : Measurable fun p : O × E × E => ((p.1, P.record p.1 p.2.1 p.2.2) : O × Rec q m) :=
    measurable_fst.prodMk (measurable_record P)
  have hind : Measurable (A.indicator (1 : O × Rec q m → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA]
  unfold MeasProcess.indLaw
  rw [lintegral_map hind hg]
  exact lintegral_prod
    (fun p : O × E × E => A.indicator (1 : O × Rec q m → ℝ≥0∞) (p.1, P.record p.1 p.2.1 p.2.2))
    (hind.comp hg).aemeasurable

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Beta ====================

section

/-!
# A lower bound for the amplitudes `β_i`

Zhou, Suzuki, arXiv:2611.05813, (18) and Proposition 4.2 (3) (pp. 26–28): with
`β_0 = η_* λ` and `β_i = η_* λ (Σ_{j<i} D_j/β_j)^{-1}`, every `β_i`, `i ≤ h`, is at least `n^{-1/16}`
for all large `n`.

The recursion gives `s_{i+1} = s_i (1 + D_i/θ)` for `i ≥ 1`, where `s_i = Σ_{j<i} D_j/β_j` and
`θ = η_* λ`. Each `D_j` is at most `C_g Q^{458 + 296(h+1)}` (`DD_le`), so `β_i ≥ θ ρ^{-i}` with
`ρ = 2 C_g Q^{458 + 296(h+1)}/θ` (`beta_ge`), and `ρ^h/θ ≤ Q^{462(h+1)} Q^{296(h+1)²}`, where the
second factor is at most `n^{1/20}` because `Q^{(h+1)²} = 2^{(h+1)³}` and `(h+1)³ ≤ log n / 13824`
for large `n`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `Q^{296(h+1)²} ≤ n^{1/20}` for large `n`. -/
lemma eventually_QQ_pow_hh_sq_le :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 96, eventually_ge_atTop 1] with n ht hn
  have ht0 := tt_nonneg n
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 24 := by linarith [hh_le n]
  have hq : tt n / 32 + 1 ≤ tt n / 24 := by linarith
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2)
      ≤ Real.exp (tt n / 32 + 1) ^ (296 * (hh n + 1) ^ 2) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((296 * (hh n + 1) ^ 2 : ℕ) : ℝ) * (tt n / 32 + 1)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 20 * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h1 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 24) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hh1 2
        have h2 : 296 * ((hh n : ℝ) + 1) ^ 2 * (tt n / 32 + 1) ≤
            296 * (tt n / 24) ^ 2 * (tt n / 24) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq (by positivity)
            (by positivity)
        have h3 : 296 * (tt n / 24) ^ 2 * (tt n / 24) = 296 / 13824 * tt n ^ 3 := by ring
        have h4 : (0 : ℝ) ≤ tt n ^ 3 := by positivity
        nlinarith

/-- Every constant is eventually below `Q`. -/
lemma eventually_const_le_QQ (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (QQ n : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_le_hh N] with n hn
  have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
  have h2 : ((2 ^ (N + 1) : ℕ) : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_pow_le_QQ hn
  push_cast at h2
  linarith

lemma sum_pow_le {K : ℝ} (hK : 2 ≤ K) (m : ℕ) : ∑ k ∈ Finset.range m, K ^ k ≤ K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ K ^ m := by positivity
    nlinarith

lemma one_le_sum_pow {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ∑ k ∈ Finset.range m, K ^ k := by
  have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h1 := Finset.single_le_sum (f := fun k => K ^ k) (fun k _ => pow_nonneg hK k) h0
  simpa using h1

section Bounds

variable (n : ℕ)

lemma QQ_two_le : (2 : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_le_QQ n

lemma PP_cast : (PP n : ℝ) = (QQ n : ℝ) ^ 64 := by simp [PP]

lemma KK_cast : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]

lemma hh_succ_le_QQ_real : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  exact_mod_cast hh_succ_le_QQ n

/-- The partial sums `Σ_{k<m} K^k`, `1 ≤ m ≤ h + 1`, lie between `1` and `Q^{74(h+1)}`. -/
lemma sumK_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ hh n + 1) :
    1 ≤ ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ∧
      ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ≤ (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hK : (2 : ℝ) ≤ (KK n : ℝ) := by
    rw [KK_cast]
    calc (2 : ℝ) ≤ (QQ n : ℝ) ^ 1 := by rw [pow_one]; exact hQ
      _ ≤ (QQ n : ℝ) ^ 74 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨one_le_sum_pow (by linarith) hm1, (sum_pow_le hK m).trans ?_⟩
  rw [KK_cast, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 74 hm)

/-- `0 < log(2 P S) ≤ Q^{65 + 74(h+1)}` and `0 < log(2P) ≤ Q^65`. -/
lemma log_bounds {Sr : ℝ} (hS1 : 1 ≤ Sr) (hS : Sr ≤ (QQ n : ℝ) ^ (74 * (hh n + 1))) :
    0 < Real.log (2 * PP n * Sr) ∧
      Real.log (2 * PP n * Sr) ≤ (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ (by linarith)
  have h1 : (2 : ℝ) ≤ 2 * PP n * Sr := by nlinarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  calc Real.log (2 * PP n * Sr) ≤ 2 * PP n * Sr := Real.log_le_self (by linarith)
    _ ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 * (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
        rw [PP_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hQ (by positivity)) hS (by linarith)
          (by positivity)
    _ = (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by ring

end Bounds

/-- `0 < D_j ≤ C_g Q^{458 + 296(h+1)}`. -/
lemma DD_le (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) :
    0 < DD c n j ∧ DD c n j ≤ c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  have hP : (PP n : ℝ) ^ 5 = (QQ n : ℝ) ^ 320 := by rw [PP_cast, ← pow_mul]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  -- `√log(2P)`
  have hlogP := log_bounds n (le_refl (1 : ℝ)) (one_le_pow₀ hQ1)
  rw [mul_one] at hlogP
  have hsq0 : 0 < Real.sqrt (Real.log (2 * PP n)) := Real.sqrt_pos.2 hlogP.1
  have hsq : Real.sqrt (Real.log (2 * PP n)) ≤ (QQ n : ℝ) ^ 65 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := by
      have h2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * PP n)
      have h3 : 2 * (PP n : ℝ) ≤ (QQ n : ℝ) ^ 65 := by
        rw [PP_cast]
        calc 2 * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = (QQ n : ℝ) ^ 65 := by ring
      linarith
    have h4 : (1 : ℝ) ≤ (QQ n : ℝ) ^ 65 := one_le_pow₀ hQ1
    calc Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := h1
      _ = (QQ n : ℝ) ^ 65 * 1 := (mul_one _).symm
      _ ≤ (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 65 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = ((QQ n : ℝ) ^ 65) ^ 2 := (sq _).symm
  have h100 : (100 : ℝ) ≤ (QQ n : ℝ) ^ 7 := by
    calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ (QQ n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hQ 7
  have hS3 : Sr ^ 3 ≤ ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hS 3
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hCg0 : 0 < c.Cg := by linarith
  rw [hDD, hP]
  constructor
  · have hS0 : 0 < Sr := by linarith
    positivity
  · calc c.Cg * (QQ n : ℝ) ^ 320 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 * Sr ^ 3 *
          Real.log (2 * PP n * Sr)
        ≤ c.Cg * (QQ n : ℝ) ^ 320 * (QQ n : ℝ) * (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 7 *
          ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
          have hS0 : 0 ≤ Sr := by linarith
          gcongr
      _ = c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by ring

/-- The recursion for `β`: `β_i ≥ θ ρ^{-i}` when `1 + D_j/θ ≤ ρ` for every `j`. -/
lemma beta_ge (c : Consts) (n : ℕ) {θ ρ : ℝ} (hθ : θ = c.eta * lamN c n) (hθ0 : 0 < θ)
    (hD : ∀ j, 0 < DD c n j) (hρ : ∀ j, 1 + DD c n j / θ ≤ ρ) (i : ℕ) :
    θ / ρ ^ i ≤ beta c n i := by
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).le hθ0.le
    linarith
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ i : ℕ, 0 < (betaAux c n (i + 1)).2 ∧ (betaAux c n (i + 1)).2 ≤ ρ ^ (i + 1) ∧
      (betaAux c n (i + 1)).1 = θ / (betaAux c n (i + 1)).2 := by
    intro i
    induction i with
    | zero =>
      have e : betaAux c n 1 = (θ * (0 + DD c n 0 / θ)⁻¹, 0 + DD c n 0 / θ) := by
        rw [hθ]
        rfl
      rw [e]
      have h2 : 0 < DD c n 0 / θ := div_pos (hD 0) hθ0
      refine ⟨by simpa using h2, ?_, ?_⟩
      · rw [zero_add, pow_one]
        linarith [hρ 0]
      · exact (div_eq_mul_inv _ _).symm
    | succ i ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (betaAux c n (i + 1)).2 := ⟨_, rfl⟩
      rw [← hs] at ih1 ih2 ih3
      have e : betaAux c n (i + 1 + 1) =
          (θ * (s + DD c n (i + 1) / (betaAux c n (i + 1)).1)⁻¹,
            s + DD c n (i + 1) / (betaAux c n (i + 1)).1) := by
        rw [hθ, hs]
        rfl
      rw [e, ih3]
      have e2 : s + DD c n (i + 1) / (θ / s) = s * (1 + DD c n (i + 1) / θ) := by
        field_simp
      rw [e2]
      have h3 : 0 < 1 + DD c n (i + 1) / θ := by
        have := div_pos (hD (i + 1)) hθ0
        linarith
      refine ⟨mul_pos ih1 h3, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul ih2 (hρ (i + 1)) h3.le (by positivity)
      · exact (div_eq_mul_inv _ _).symm
  cases i with
  | zero =>
    have e : beta c n 0 = θ := by
      rw [hθ]
      rfl
    rw [e, pow_zero, div_one]
  | succ i =>
    obtain ⟨h1, h2, h3⟩ := key i
    have e : beta c n (i + 1) = (betaAux c n (i + 1)).1 := rfl
    rw [e, h3]
    exact div_le_div_of_nonneg_left hθ0.le h1 h2

/-- **The amplitudes are at least `n^{-1/16}`** (Proposition 4.2 (3) of the source, for every
level). -/
theorem eventually_beta_ge (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ hh n → (n : ℝ) ^ (-((1 : ℝ) / 16)) ≤ beta c n i := by
  filter_upwards [eventually_QQ_pow_hh_sq_le,
    eventually_QQ_pow_hh_le 462 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_const_le_QQ (2 * c.Cg), eventually_const_le_QQ (1 / (c.eta * c.lam)),
    eventually_ge_atTop 1] with n hsq hlin hA1 hA2 hn i hi
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hh n + 1 := ⟨_, rfl⟩
  rw [← hH] at hsq hlin
  have hHQ : (H : ℝ) ≤ (QQ n : ℝ) := by
    rw [hH]
    push_cast
    exact hh_succ_le_QQ_real n
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    rw [hH]
    push_cast
    have : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    linarith
  -- `θ` and `1/θ ≤ Q³`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c.eta * lamN c n := ⟨_, rfl⟩
  have hθe : θ = c.eta * c.lam / (H : ℝ) ^ 2 := by
    rw [hθ, hH]
    unfold lamN
    push_cast
    ring
  have hel : 0 < c.eta * c.lam := mul_pos hη hlam
  have hθ0 : 0 < θ := by
    rw [hθe]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθe, div_le_one (by positivity)]
    have h1 : c.eta * c.lam ≤ 1 := by
      have h3 := mul_le_mul hη1 hlam1 hlam.le zero_le_one
      linarith
    have h2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH1
    linarith
  have hθinv : 1 / θ ≤ (QQ n : ℝ) ^ 3 := by
    have e : 1 / θ = 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 := by
      rw [hθe]
      field_simp
    rw [e]
    calc 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 2 :=
          mul_le_mul hA2 (pow_le_pow_left₀ (by linarith) hHQ 2) (by positivity) (by linarith)
      _ = (QQ n : ℝ) ^ 3 := by ring
  -- `ρ`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 458 + 296 * H := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 2 * c.Cg * (QQ n : ℝ) ^ E / θ := ⟨_, rfl⟩
  have hD := fun j => DD_le c hCg n j
  rw [← hH, ← hE] at hD
  have hQE : (1 : ℝ) ≤ (QQ n : ℝ) ^ E := one_le_pow₀ hQ1
  have hρ : ∀ j, 1 + DD c n j / θ ≤ ρ := by
    intro j
    have h1 : DD c n j / θ ≤ c.Cg * (QQ n : ℝ) ^ E / θ :=
      div_le_div_of_nonneg_right (hD j).2 hθ0.le
    have h2 : 1 ≤ c.Cg * (QQ n : ℝ) ^ E / θ := by
      rw [le_div_iff₀ hθ0]
      have h3 := one_le_mul_of_one_le_of_one_le hCg hQE
      linarith
    rw [hρd]
    have e : 2 * c.Cg * (QQ n : ℝ) ^ E / θ =
        c.Cg * (QQ n : ℝ) ^ E / θ + c.Cg * (QQ n : ℝ) ^ E / θ := by ring
    rw [e]
    linarith
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).1.le hθ0.le
    linarith
  have hρle : ρ ≤ (QQ n : ℝ) ^ (E + 4) := by
    rw [hρd, div_eq_mul_one_div]
    calc 2 * c.Cg * (QQ n : ℝ) ^ E * (1 / θ) ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ E * (QQ n : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA1 (by positivity)) hθinv
            (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ (E + 4) := by ring
  -- `ρ^i / θ ≤ n^{1/16}`
  have hiH : i + 1 ≤ H := by omega
  have hbig : ρ ^ i * (1 / θ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ρ ^ i * (1 / θ) ≤ ((QQ n : ℝ) ^ (E + 4)) ^ i * (QQ n : ℝ) ^ (E + 4) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hρle i)
            (hθinv.trans (pow_le_pow_right₀ hQ1 (by omega))) (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ ((E + 4) * (i + 1)) := by ring
      _ ≤ (QQ n : ℝ) ^ ((E + 4) * H) := pow_le_pow_right₀ hQ1 (Nat.mul_le_mul_left _ hiH)
      _ = (QQ n : ℝ) ^ (462 * H) * (QQ n : ℝ) ^ (296 * H ^ 2) := by
          rw [hE, ← pow_add]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul hlin hsq (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100 + 1 / 20) := (Real.rpow_add hn0 _ _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hb := beta_ge c n hθ hθ0 (fun j => (hD j).1) hρ i
  refine le_trans ?_ hb
  rw [Real.rpow_neg hn0.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : ρ ^ i * (1 / θ) * θ = ρ ^ i := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_right hbig hθ0.le
  rw [h5] at h6
  linarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Tensor.Telescope ====================

section

/-!
# A telescoping estimate for products of orthogonal projections

Used for the angle between two tensor subspaces (Zhou, Suzuki, arXiv:2611.05813, Appendix A,
Lemmas A.1 and A.2). Let `R_1, …, R_m` be orthogonal projections of a real inner product space, not
necessarily commuting, and `Π = (1 − R_1) ⋯ (1 − R_m)`. Then for all `X`, `Y`

`(⟨X, Y⟩ − ⟨X, Π Y⟩)² ≤ (Σ_g ‖R_g X‖²) (‖Y‖² − ‖Π Y‖²)`,

because `Y − Π Y = Σ_g R_g Π_{>g} Y` and `Σ_g ‖R_g Π_{>g} Y‖² = ‖Y‖² − ‖Π Y‖²` by Pythagoras for each
projection. In particular `⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²` when `Π Y = 0` (`telescope_zero`), which
replaces the simultaneous diagonalization of commuting projections in Lemma A.2. Applied twice
(`two_level`) it also replaces the dual tensor of Lemma A.1.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal projection, as an endomorphism: idempotent and symmetric. -/
structure IsProj (R : Module.End ℝ H) : Prop where
  idem : ∀ x, R (R x) = R x
  symm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫

lemma IsProj.inner_self {R : Module.End ℝ H} (hR : IsProj R) (x y : H) :
    ⟪R x, R y⟫ = ⟪x, R y⟫ := by
  rw [hR.symm, hR.idem]

lemma IsProj.norm_sq {R : Module.End ℝ H} (hR : IsProj R) (y : H) :
    ‖y‖ ^ 2 = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by
  have h0 : ⟪R y, y - R y⟫ = 0 := by
    rw [inner_sub_right, hR.inner_self y y, hR.symm y y, sub_self]
  have h1 : y = R y + (y - R y) := by abel
  calc ‖y‖ ^ 2 = ‖R y + (y - R y)‖ ^ 2 := by rw [← h1]
    _ = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring

lemma IsProj.norm_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

lemma IsProj.norm_sub_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖y - R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖y - R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- `(1 − R_1) ⋯ (1 − R_m)`. -/
def killOp (Rs : List (Module.End ℝ H)) : Module.End ℝ H := (Rs.map fun R => 1 - R).prod

lemma killOp_nil : killOp ([] : List (Module.End ℝ H)) = 1 := rfl

lemma killOp_cons (R : Module.End ℝ H) (Rs : List (Module.End ℝ H)) (y : H) :
    killOp (R :: Rs) y = killOp Rs y - R (killOp Rs y) := by
  simp [killOp, List.map_cons, List.prod_cons]

lemma add_sq_le_of_sq_le {d e p q u v : ℝ} (hd : d ^ 2 ≤ q * v) (he : e ^ 2 ≤ p * u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d + e) ^ 2 ≤ (p + q) * (u + v) := by
  have h1 : (d * e) ^ 2 ≤ ((p * v + q * u) / 2) ^ 2 := by
    have h2 : d ^ 2 * e ^ 2 ≤ q * v * (p * u) :=
      mul_le_mul hd he (sq_nonneg e) (mul_nonneg hq hv)
    nlinarith [sq_nonneg (p * v - q * u)]
  have h3 : |d * e| ≤ (p * v + q * u) / 2 :=
    abs_le_of_sq_le_sq h1 (by positivity)
  have h4 := (abs_le.1 h3).2
  nlinarith

/-- **The telescoping estimate.** -/
theorem telescope (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H) :
    (⟪X, Y⟫ - ⟪X, killOp Rs Y⟫) ^ 2 ≤
        (Rs.map fun R => ‖R X‖ ^ 2).sum * (‖Y‖ ^ 2 - ‖killOp Rs Y‖ ^ 2) ∧
      ‖killOp Rs Y‖ ≤ ‖Y‖ := by
  induction Rs with
  | nil => simp [killOp_nil]
  | cons R Rs ih =>
    have hR : IsProj R := hRs R List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')
    obtain ⟨Y', hY'⟩ : ∃ Y' : H, Y' = killOp Rs Y := ⟨_, rfl⟩
    rw [← hY'] at ih1 ih2
    rw [killOp_cons, ← hY']
    have hpy := hR.norm_sq Y'
    have hS : 0 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.1 hx
        positivity
    have hv : 0 ≤ ‖Y‖ ^ 2 - ‖Y'‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg Y') ih2 2
      linarith
    have he : ⟪X, R Y'⟫ ^ 2 ≤ ‖R X‖ ^ 2 * ‖R Y'‖ ^ 2 := by
      rw [← hR.inner_self X Y', ← mul_pow]
      have h1 := abs_le.1 (abs_real_inner_le_norm (R X) (R Y'))
      exact sq_le_sq' h1.1 h1.2
    constructor
    · have e1 : ⟪X, Y⟫ - ⟪X, Y' - R Y'⟫ = (⟪X, Y⟫ - ⟪X, Y'⟫) + ⟪X, R Y'⟫ := by
        rw [inner_sub_right]; ring
      have e2 : ‖Y‖ ^ 2 - ‖Y' - R Y'‖ ^ 2 = ‖R Y'‖ ^ 2 + (‖Y‖ ^ 2 - ‖Y'‖ ^ 2) := by
        rw [hpy]; ring
      rw [e1, e2, List.map_cons, List.sum_cons]
      exact add_sq_le_of_sq_le ih1 he (sq_nonneg _) hS (sq_nonneg _) hv
    · exact (hR.norm_sub_le Y').trans ih2

/-- If the product of the complements annihilates `Y`, then
`⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²`. -/
theorem telescope_zero (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H)
    (hY : killOp Rs Y = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum * ‖Y‖ ^ 2 := by
  have h := (telescope Rs hRs X Y).1
  rw [hY, inner_zero_right, norm_zero] at h
  simpa using h

/-- **Two levels.** Each projection `R g` of a list comes with a second list `Ss g`. If `Y` is
annihilated by the complements of the `R g`, `X` by the complements of every `Ss g`, and
`‖S (R g) W‖ ≤ a ‖R g W‖` for `S` in `Ss g`, then `⟨X, Y⟩² ≤ N₂ N₁ a² ‖X‖² ‖Y‖²`, with `N₂`, `N₁`
bounds for the lengths of the lists. -/
theorem two_level {γ : Type*} (gs : List γ) (R : γ → Module.End ℝ H)
    (Ss : γ → List (Module.End ℝ H)) (hRs : ∀ g ∈ gs, IsProj (R g))
    (hSs : ∀ g ∈ gs, ∀ S ∈ Ss g, IsProj S) {a : ℝ}
    (hdecay : ∀ g ∈ gs, ∀ S ∈ Ss g, ∀ W : H, ‖S (R g W)‖ ≤ a * ‖R g W‖) {N₁ N₂ : ℕ}
    (hN₁ : ∀ g ∈ gs, (Ss g).length ≤ N₁) (hN₂ : gs.length ≤ N₂) (X Y : H)
    (hY : killOp (gs.map R) Y = 0) (hX : ∀ g ∈ gs, killOp (Ss g) X = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (N₂ : ℝ) * N₁ * a ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hone : ∀ g ∈ gs, ‖R g X‖ ^ 2 ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
    intro g hg
    have hRp := hRs g hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R g X‖ ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := telescope_zero (Ss g) (hSs g hg) (R g X) X (hX g hg)
    have h2 : ⟪R g X, X⟫ = t := by
      rw [ht, hRp.symm X X, ← hRp.inner_self X X, real_inner_self_eq_norm_sq]
    have h3 : ((Ss g).map fun S => ‖S (R g X)‖ ^ 2).sum ≤ (N₁ : ℝ) * (a ^ 2 * t) := by
      have h4 : ∀ x ∈ (Ss g).map (fun S => ‖S (R g X)‖ ^ 2), x ≤ a ^ 2 * t := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have h5 := hdecay g hg S hS X
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [mul_pow, ← ht] at h6
        exact h6
      have h7 := List.sum_le_card_nsmul _ _ h4
      rw [List.length_map, nsmul_eq_mul] at h7
      have h8 : ((Ss g).length : ℝ) * (a ^ 2 * t) ≤ (N₁ : ℝ) * (a ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁ g hg) (by positivity)
      exact h7.trans h8
    rw [h2] at h1
    have h9 : t ^ 2 ≤ (N₁ : ℝ) * (a ^ 2 * t) * ‖X‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    rw [← ht]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; positivity
    · have h10 : t * t ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 * t := by nlinarith
      exact le_of_mul_le_mul_right h10 hpos
  have hproj : ∀ R' ∈ gs.map R, IsProj R' := by
    intro R' hR'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
    exact hRs g hg
  have h1 := telescope_zero (gs.map R) hproj X Y hY
  have h2 : ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum ≤
      (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) := by
    have h4 : ∀ x ∈ (gs.map R).map (fun R' => ‖R' X‖ ^ 2), x ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
      intro x hx
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
      exact hone g hg
    have h7 := List.sum_le_card_nsmul _ _ h4
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity))
  calc ⟪X, Y⟫ ^ 2 ≤ ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum * ‖Y‖ ^ 2 := h1
    _ ≤ (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) * ‖Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

/-- If the projections of a list commute and the complements of two of them (at different
indices) already annihilate `Z`, then so does the product of all the complements. -/
lemma killOp_map_eq_zero {γ : Type*} [DecidableEq γ] (gs : List γ) (R : γ → Module.End ℝ H)
    (hcomm : ∀ g ∈ gs, ∀ g' ∈ gs, Commute (R g) (R g')) {g₁ g₂ : γ} (h₁ : g₁ ∈ gs)
    (h₂ : g₂ ∈ gs) (hne : g₁ ≠ g₂) (Z : H) (hZ : (1 - R g₁) ((1 - R g₂) Z) = 0) :
    killOp (gs.map R) Z = 0 := by
  have h₂' : g₂ ∈ gs.erase g₁ := (List.mem_erase_of_ne hne.symm).2 h₂
  have hperm : gs.Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) := by
    have p1 : gs.Perm (g₁ :: gs.erase g₁) := List.perm_cons_erase h₁
    have p2 : (gs.erase g₁).Perm (g₂ :: (gs.erase g₁).erase g₂) := List.perm_cons_erase h₂'
    have p3 : (g₁ :: gs.erase g₁).Perm (g₁ :: g₂ :: (gs.erase g₁).erase g₂) := p2.cons g₁
    have p4 : (g₁ :: g₂ :: (gs.erase g₁).erase g₂).Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) :=
      (List.perm_append_comm (l₁ := [g₁, g₂]) (l₂ := (gs.erase g₁).erase g₂))
    exact (p1.trans p3).trans p4
  have hpw : (gs.map fun g => 1 - R g).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun A hA B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hA
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm g hg g' hg'))
  have hprod : killOp (gs.map R) =
      ((((gs.erase g₁).erase g₂) ++ [g₁, g₂]).map fun g => 1 - R g).prod := by
    unfold killOp
    rw [List.map_map]
    exact List.Perm.prod_eq' (hperm.map _) hpw
  rw [hprod, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Module.End.mul_apply, Module.End.mul_apply, hZ, map_zero]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Slots ====================

section

/-!
# Projections acting on the slots of a tensor

A tensor of order `M` over `ℝ^n` is a function of a multi-index `ι : M → Fin n`. For a slot `m` and
vectors `a`, `b`, `slotOp m a b` is the rank-one operator `a bᵀ` acting on slot `m`:

`(slotOp m a b T)(ι) = a(ι m) Σ_c b(c) T(ι[m ↦ c])`.

Everything follows from one change of variables, the involution `(ι, c) ↦ (ι[m ↦ c], ι m)`
(`sum_swap`): the adjoint of `slotOp m a b` is `slotOp m b a`; operators at the same slot compose
like rank-one matrices; operators at different slots commute; and a pure tensor `⊗ v_m` is mapped
to `⟨b, v_m⟩` times the pure tensor with `v_m` replaced by `a`. For a unit vector `w`,
`slotOp m w w` is the orthogonal projection onto `w` in slot `m`, and `slotProd l w` is the
projection onto `⊗_{m ∈ l} w_m` in the slots of a list `l` without repetition. These are the
projections `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813 (p. 91).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- Tensors of order `M` over `ℝ^n`. -/
abbrev Ten (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) := EuclideanSpace ℝ (M → Fin n)

lemma inner_ten (T T' : Ten M n) : ⟪T, T'⟫ = ∑ ι, T ι * T' ι := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp [mul_comm]

/-- The change of variables `(ι, c) ↦ (ι[m ↦ c], ι m)`. -/
lemma sum_swap (m : M) (Ψ : (M → Fin n) → Fin n → ℝ) :
    ∑ ι, ∑ c, Ψ ι c = ∑ ι, ∑ c, Ψ (Function.update ι m c) (ι m) := by
  let e : (M → Fin n) × Fin n ≃ (M → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e (fun p => Ψ p.1 p.2)).symm

/-- The rank-one operator `a bᵀ` acting on slot `m`. -/
def slotOp (m : M) (a b : Fin n → ℝ) : Module.End ℝ (Ten M n) where
  toFun T := WithLp.toLp 2 fun ι => a (ι m) * ∑ c, b c * T (Function.update ι m c)
  map_add' T T' := by
    ext ι
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext ι
    simp [Finset.mul_sum, mul_left_comm]

lemma slotOp_apply (m : M) (a b : Fin n → ℝ) (T : Ten M n) (ι : M → Fin n) :
    slotOp m a b T ι = a (ι m) * ∑ c, b c * T (Function.update ι m c) := rfl

/-- The adjoint of `a bᵀ` is `b aᵀ`. -/
lemma slotOp_adjoint (m : M) (a b : Fin n → ℝ) (T T' : Ten M n) :
    ⟪slotOp m a b T, T'⟫ = ⟪T, slotOp m b a T'⟫ := by
  rw [inner_ten, inner_ten]
  have h1 : ∀ ι : M → Fin n, slotOp m a b T ι * T' ι =
      ∑ c, a (ι m) * b c * T (Function.update ι m c) * T' ι := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ ι : M → Fin n, T ι * slotOp m b a T' ι =
      ∑ c, a c * b (ι m) * T ι * T' (Function.update ι m c) := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1, h2]
  rw [sum_swap m]
  simp

/-- Two operators at the same slot compose like rank-one matrices. -/
lemma slotOp_comp_same (m : M) (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m a' b' T) = (∑ c, b c * a' c) • slotOp m a b' T := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply, slotOp_apply]
  have h : ∀ c : Fin n, b c * slotOp m a' b' T (Function.update ι m c) =
      b c * a' c * ∑ c', b' c' * T (Function.update ι m c') := by
    intro c
    rw [slotOp_apply]
    simp only [Function.update_self, Function.update_idem]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Operators at different slots commute. -/
lemma slotOp_comm {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m' a' b' T) = slotOp m' a' b' (slotOp m a b T) := by
  ext ι
  rw [slotOp_apply, slotOp_apply]
  have h1 : ∀ c : Fin n, b c * slotOp m' a' b' T (Function.update ι m c) =
      ∑ c', a' (ι m') * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c
    rw [slotOp_apply, Function.update_of_ne hne.symm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c' : Fin n, b' c' * slotOp m a b T (Function.update ι m' c') =
      ∑ c, a (ι m) * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c'
    rw [slotOp_apply, Function.update_of_ne hne, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hne.symm]
    ring
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

lemma slotOp_commute {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) :
    Commute (slotOp (n := n) m a b) (slotOp m' a' b') :=
  LinearMap.ext fun T => slotOp_comm hne a b a' b' T

/-- `w` is a unit vector. -/
def IsUnitVec (w : Fin n → ℝ) : Prop := ∑ c, w c * w c = 1

/-- For a unit vector `w`, `w wᵀ` at slot `m` is an orthogonal projection. -/
lemma slotOp_isProj (m : M) {w : Fin n → ℝ} (hw : IsUnitVec w) :
    IsProj (slotOp (M := M) m w w) where
  idem T := by rw [slotOp_comp_same, hw, one_smul]
  symm T T' := slotOp_adjoint m w w T T'

lemma norm_sq_slotOp (m : M) (a : Fin n → ℝ) {b : Fin n → ℝ} (hb : IsUnitVec b) (Z : Ten M n) :
    ‖slotOp m a b Z‖ ^ 2 = (∑ c, a c * a c) * ‖slotOp m b b Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, slotOp_adjoint, slotOp_comp_same, real_inner_smul_right,
    ← (slotOp_isProj m hb).inner_self Z Z, real_inner_self_eq_norm_sq]

/-- For unit vectors, `‖P_a P_b Z‖ = |⟨a, b⟩| ‖P_b Z‖` at one slot. -/
lemma norm_slotOp_slotOp (m : M) {a b : Fin n → ℝ} (ha : IsUnitVec a) (hb : IsUnitVec b)
    (Z : Ten M n) :
    ‖slotOp m a a (slotOp m b b Z)‖ = |∑ c, a c * b c| * ‖slotOp m b b Z‖ := by
  rw [slotOp_comp_same, norm_smul, Real.norm_eq_abs]
  congr 1
  have h := norm_sq_slotOp m a hb Z
  rw [ha, one_mul] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-! ## Pure tensors -/

/-- The pure tensor `⊗_m v_m`. -/
def pureT (v : M → Fin n → ℝ) : Ten M n := WithLp.toLp 2 fun ι => ∏ m, v m (ι m)

lemma pureT_apply (v : M → Fin n → ℝ) (ι : M → Fin n) : pureT v ι = ∏ m, v m (ι m) := rfl

lemma slotOp_pureT (m : M) (a b : Fin n → ℝ) (v : M → Fin n → ℝ) :
    slotOp m a b (pureT v) = (∑ c, b c * v m c) • pureT (Function.update v m a) := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply]
  have h1 : ∀ c : Fin n, pureT v (Function.update ι m c) =
      v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    intro c
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have h2 : pureT (Function.update v m a) ι =
      a (ι m) * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  simp_rw [h1]
  rw [h2]
  have h3 : ∀ c : Fin n, b c * (v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m')) =
      b c * v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := fun c => by ring
  simp_rw [h3]
  rw [← Finset.sum_mul]
  ring

lemma inner_pureT (v v' : M → Fin n → ℝ) :
    ⟪pureT v, pureT v'⟫ = ∏ m, ∑ c, v m c * v' m c := by
  rw [inner_ten, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [pureT_apply, pureT_apply, Finset.prod_mul_distrib]

lemma norm_pureT {v : M → Fin n → ℝ} (hv : ∀ m, IsUnitVec (v m)) : ‖pureT v‖ = 1 := by
  have h : ‖pureT v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_eq_one fun m _ => hv m
  have h0 : (0 : ℝ) ≤ ‖pureT v‖ := norm_nonneg _
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Levels ====================

section

/-!
# The levels of the slots, and disjoint chunks of slots

Zhou, Suzuki, arXiv:2611.05813, §4.1: the tensor `ψ_j` has `S_j = Σ_{k ≤ h−j} K^k` slots, the first
one carrying the direction of block `j`, the next `K` that of block `j+1`, and so on. With
`sig K k = Σ_{l < k} K^l`, slot `r` has level `k` exactly when `sig K k ≤ r < sig K (k+1)`
(`slotLevel_sig_add`, `slotLevel_le`).

For `j < i`, `p ≥ 4` and `(t s) k' ≤ K`, the tensor `ψ_j^{⊗p}` contains `4 t s` pairwise disjoint
chunks of slots, each with `k' K^{l'}` slots of level `i + l'` for every `l' ≤ h − i`
(`chunkSlot`); this is the room used in the proof of Lemma 5.8 (p. 43), where the tensor contains
`ψ_i^{⊗N}` with `N = p K^{i−j} ≥ 4K`.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

/-- `sig K k = Σ_{l < k} K^l`: the first slot of level `k`. -/
def sig (K k : ℕ) : ℕ := ∑ l ∈ Finset.range k, K ^ l

lemma sig_succ (K k : ℕ) : sig K (k + 1) = sig K k + K ^ k := Finset.sum_range_succ _ _

lemma sig_mono (K : ℕ) {k k' : ℕ} (h : k ≤ k') : sig K k ≤ sig K k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma le_sig {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ sig K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sig_succ]
    have : 1 ≤ K ^ k := Nat.one_le_pow _ _ hK
    omega

/-- Slot `sig K k + c` with `c < K^k` has level `k`. -/
lemma slotLevel_sig_add {K : ℕ} (hK : 1 ≤ K) (k c : ℕ) (hc : c < K ^ k) :
    slotLevel K (sig K k + c) = k := by
  unfold slotLevel
  have h : (Finset.range (sig K k + c + 1)).filter
      (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ sig K k + c) = Finset.range k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have h' : sig K (k' + 1) ≤ sig K k + c := h
      by_contra hk
      have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
      rw [sig_succ] at h1
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · have := le_sig hK k
        omega
      · have h1 : sig K (k' + 1) ≤ sig K k := sig_mono K (by omega)
        exact h1.trans (Nat.le_add_right _ _)
  rw [h, Finset.card_range]

/-- A slot before `sig K (k+1)` has level at most `k`. -/
lemma slotLevel_le {K : ℕ} (k r : ℕ) (hr : r < sig K (k + 1)) : slotLevel K r ≤ k := by
  unfold slotLevel
  have h : (Finset.range (r + 1)).filter (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ r) ⊆
      Finset.range k := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have h' : sig K (k' + 1) ≤ r := hk'.2
    rw [Finset.mem_range]
    by_contra hk
    have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
    omega
  calc _ ≤ (Finset.range k).card := Finset.card_le_card h
    _ = k := Finset.card_range k

lemma S_eq_sig (n : ℕ) (j : Lvl n) : S n j = sig (KK n) (hh n - j + 1) := rfl

lemma one_le_KK (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)

lemma S_pos (n : ℕ) (j : Lvl n) : 0 < S n j := by
  rw [S_eq_sig]
  have := le_sig (one_le_KK n) (hh n - j + 1)
  omega

lemma four_le_deg {n : ℕ} (p : Deg n) : 4 ≤ p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.1

/-- The level of a slot of `ψ_j^{⊗p}`. -/
noncomputable def lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : ℕ :=
  (j : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j)

lemma lvl_le {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : lvl j p m ≤ hh n := by
  unfold lvl
  have h1 : (m : ℕ) % S n j < sig (KK n) (hh n - j + 1) := by
    rw [← S_eq_sig]
    exact Nat.mod_lt _ (S_pos n j)
  have h2 := slotLevel_le (hh n - j) _ h1
  have h3 : (j : ℕ) ≤ hh n := Nat.lt_succ_iff.1 j.2
  omega

lemma le_lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : (j : ℕ) ≤ lvl j p m :=
  Nat.le_add_right _ _

/-! ## Chunks -/

section Chunks

variable {n : ℕ} {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The index set of one chunk: for each `l' ≤ h − i`, `k' K^{l'}` positions. -/
abbrev ChunkIdx (n : ℕ) (i : Lvl n) (k' : ℕ) := Σ l' : Fin (hh n - i + 1), Fin (k' * KK n ^ (l' : ℕ))

/-- The position inside one copy of `ψ_j` of an element of chunk `q`. -/
noncomputable def chunkPos (n : ℕ) (i j : Lvl n) {k' : ℕ} (q : ℕ) (z : ChunkIdx n i k') : ℕ :=
  sig (KK n) ((i : ℕ) - j + z.1) + (q * (k' * KK n ^ (z.1 : ℕ)) + z.2)

include hji hk in
lemma chunkPos_lt_pow {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < KK n ^ ((i : ℕ) - j + z.1) := by
  have hK := one_le_KK n
  have hji' : (j : ℕ) < i := hji
  have h1 : (z.2 : ℕ) < k' * KK n ^ (z.1 : ℕ) := z.2.2
  have h2 : q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < ts * (k' * KK n ^ (z.1 : ℕ)) := by
    calc q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < q * (k' * KK n ^ (z.1 : ℕ)) + k' * KK n ^ (z.1 : ℕ) :=
          Nat.add_lt_add_left h1 _
      _ = (q + 1) * (k' * KK n ^ (z.1 : ℕ)) := by ring
      _ ≤ ts * (k' * KK n ^ (z.1 : ℕ)) := Nat.mul_le_mul_right _ hq
  have h3 : ts * (k' * KK n ^ (z.1 : ℕ)) ≤ KK n ^ ((i : ℕ) - j + z.1) := by
    calc ts * (k' * KK n ^ (z.1 : ℕ)) = ts * k' * KK n ^ (z.1 : ℕ) := by ring
      _ ≤ KK n * KK n ^ (z.1 : ℕ) := Nat.mul_le_mul_right _ hk
      _ ≤ KK n ^ ((i : ℕ) - j) * KK n ^ (z.1 : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = KK n ^ ((i : ℕ) - j + z.1) := (pow_add _ _ _).symm
  omega

include hji hk in
lemma chunkPos_lt {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') : chunkPos n i j q z < S n j := by
  have h1 := chunkPos_lt_pow hji hk hq z
  have h2 : sig (KK n) ((i : ℕ) - j + z.1 + 1) ≤ sig (KK n) (hh n - j + 1) := by
    refine sig_mono _ ?_
    have h3 : (z.1 : ℕ) < hh n - i + 1 := z.1.2
    have h4 : (j : ℕ) < i := hji
    have h5 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
    omega
  rw [sig_succ] at h2
  rw [S_eq_sig]
  unfold chunkPos
  omega

include hji hk in
lemma slotLevel_chunkPos {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    slotLevel (KK n) (chunkPos n i j q z) = (i : ℕ) - j + z.1 :=
  slotLevel_sig_add (one_le_KK n) _ _ (chunkPos_lt_pow hji hk hq z)

/-- The slot of `ψ_j^{⊗p}` in copy `e < 4`, chunk `q`, at the index `z`. -/
noncomputable def chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') : Fin (p.1 * S n j) :=
  ⟨(e : ℕ) * S n j + chunkPos n i j q z, by
    have h1 := chunkPos_lt hji hk q.2 z
    have h2 : ((e : ℕ) + 1) * S n j ≤ p.1 * S n j :=
      Nat.mul_le_mul_right _ (by have := e.2; have := four_le_deg p; omega)
    have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
    omega⟩

lemma chunkSlot_mod (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) % S n j = chunkPos n i j q z := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) % S n j = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (chunkPos_lt hji hk q.2 z)]

lemma chunkSlot_div (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) / S n j = e := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) / S n j = _
  have h1 := chunkPos_lt hji hk q.2 z
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
  omega

/-- The level of a chunk slot. -/
lemma lvl_chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    lvl j p (chunkSlot hji p hk e q z) = (i : ℕ) + z.1 := by
  unfold lvl
  rw [chunkSlot_mod, slotLevel_chunkPos hji hk q.2 z]
  have h4 : (j : ℕ) < i := hji
  omega

/-- Different copies, chunks or indices give different slots. -/
lemma chunkSlot_injective {e e' : Fin (2 * 2)} {q q' : Fin ts} {z z' : ChunkIdx n i k'}
    (h : chunkSlot hji p hk e q z = chunkSlot hji p hk e' q' z') : e = e' ∧ q = q' ∧ z = z' := by
  have hd : (e : ℕ) = e' := by rw [← chunkSlot_div hji p hk e q z, h, chunkSlot_div]
  have hm : chunkPos n i j q z = chunkPos n i j q' z' := by
    rw [← chunkSlot_mod hji p hk e q z, h, chunkSlot_mod]
  have hl : (z.1 : ℕ) = z'.1 := by
    have h1 := slotLevel_chunkPos hji hk q.2 z
    have h2 := slotLevel_chunkPos hji hk q'.2 z'
    rw [hm] at h1
    omega
  obtain ⟨l', c⟩ := z
  obtain ⟨l'', c'⟩ := z'
  have hl' : l' = l'' := Fin.ext hl
  subst hl'
  unfold chunkPos at hm
  have hw : 0 < k' * KK n ^ (l' : ℕ) := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hqc : q.1 * (k' * KK n ^ (l' : ℕ)) + c = q'.1 * (k' * KK n ^ (l' : ℕ)) + c' := by
    simpa using hm
  have hq1 : (q.1 * (k' * KK n ^ (l' : ℕ)) + c) / (k' * KK n ^ (l' : ℕ)) = q.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c.2
    have h3 : (q.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hq2 : (q'.1 * (k' * KK n ^ (l' : ℕ)) + c') / (k' * KK n ^ (l' : ℕ)) = q'.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c'.2
    have h3 : (q'.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q'.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hqq : q.1 = q'.1 := by rw [← hq1, hqc, hq2]
  have hcc : (c : ℕ) = c' := by
    rw [hqq] at hqc
    omega
  exact ⟨Fin.ext hd, Fin.ext hqq, by rw [Fin.ext hcc]⟩

end Chunks

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Cutoff ====================

section

/-!
# The radial cutoff vanishes to second order at its zeros

Zhou, Suzuki, arXiv:2611.05813, footnote 2 (p. 24): `χ = 1` on `[0.7, 0.95]`, with support
`[0.65, 1]`. In the proof of Lemma 5.8 (p. 43) the source uses that the cutoff `C_j` is smooth and
nonnegative, so that its gradient vanishes at its zeros. Here the same conclusion is drawn from an
explicit bound: `χ(r) ≤ C (r − r₀)²` whenever `χ(r₀) = 0` (`chiCut_le_sq_of_zero`), which follows
from `e^{−1/t} ≤ 2t²`. No derivative of `χ` is needed.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

lemma bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  unfold bumpRho
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma bumpRho_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpRho t = 0 := by
  unfold bumpRho
  rw [if_neg (not_lt.2 h)]

lemma bumpRho_pos {t : ℝ} (h : 0 < t) : 0 < bumpRho t := by
  unfold bumpRho
  rw [if_pos h]
  exact Real.exp_pos _

lemma bumpRho_le_sq {t : ℝ} (h : 0 < t) : bumpRho t ≤ 2 * t ^ 2 := by
  unfold bumpRho
  rw [if_pos h]
  have hx : 0 < 1 / t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  have h2 : (1 / t) ^ 2 / 2 ≤ Real.exp (1 / t) := by nlinarith [sq_nonneg (1 / t)]
  have h3 : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 * t ^ 2)⁻¹ = (1 / t) ^ 2 / 2 := by
        field_simp
    _ ≤ _ := h2

/-- One factor of `χ`: `G(a) = ϱ(a) / (ϱ(a) + ϱ(1/20 − a))`. -/
noncomputable def Gcut (a : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho (1 / 20 - a))

/-- The constant of the quadratic bound. -/
noncomputable def Cg : ℝ := 2 * Real.exp 40

lemma Cg_pos : 0 < Cg := by
  unfold Cg
  positivity

lemma Gcut_nonneg (a : ℝ) : 0 ≤ Gcut a :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_le_one (a : ℝ) : Gcut a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg _))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_of_nonpos {a : ℝ} (h : a ≤ 0) : Gcut a = 0 := by
  unfold Gcut
  rw [bumpRho_of_nonpos h, zero_div]

lemma Gcut_pos {a : ℝ} (h : 0 < a) : 0 < Gcut a :=
  div_pos (bumpRho_pos h) (add_pos_of_pos_of_nonneg (bumpRho_pos h) (bumpRho_nonneg _))

lemma Gcut_le_sq {a : ℝ} (h : 0 ≤ a) : Gcut a ≤ Cg * a ^ 2 := by
  have he : (800 : ℝ) ≤ Real.exp 40 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)
    norm_num at this
    linarith
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, Gcut_of_nonpos le_rfl]
    simp
  by_cases hbig : (1 : ℝ) / 40 ≤ a
  · have h1 : (1 : ℝ) / 1600 ≤ a ^ 2 := by nlinarith
    have h2 : 1 ≤ Cg * a ^ 2 := by
      unfold Cg
      nlinarith [Real.exp_pos 40]
    exact (Gcut_le_one a).trans h2
  · have hb : (1 : ℝ) / 40 < 1 / 20 - a := by
      have := not_le.1 hbig
      linarith
    have hb0 : 0 < 1 / 20 - a := by linarith
    have hρb : Real.exp (-40) ≤ bumpRho (1 / 20 - a) := by
      unfold bumpRho
      rw [if_pos hb0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hb0]
      linarith
    have hden : 0 < bumpRho a + bumpRho (1 / 20 - a) :=
      add_pos_of_pos_of_nonneg (bumpRho_pos hpos) (bumpRho_nonneg _)
    unfold Gcut
    rw [div_le_iff₀ hden]
    have h1 := bumpRho_le_sq hpos
    have h2 : 1 ≤ Real.exp 40 * bumpRho (1 / 20 - a) := by
      have h3 : Real.exp 40 * Real.exp (-40) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 40 * Real.exp (-40) := h3.symm
        _ ≤ Real.exp 40 * bumpRho (1 / 20 - a) :=
            mul_le_mul_of_nonneg_left hρb (Real.exp_pos _).le
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h5 : 0 ≤ Cg * a ^ 2 * bumpRho a :=
      mul_nonneg (mul_nonneg Cg_pos.le h4) (bumpRho_nonneg a)
    calc bumpRho a ≤ 2 * a ^ 2 := h1
      _ ≤ 2 * a ^ 2 * (Real.exp 40 * bumpRho (1 / 20 - a)) := le_mul_of_one_le_right (by positivity) h2
      _ = Cg * a ^ 2 * bumpRho (1 / 20 - a) := by unfold Cg; ring
      _ ≤ Cg * a ^ 2 * (bumpRho a + bumpRho (1 / 20 - a)) := by nlinarith

lemma chiCut_eq (r : ℝ) : chiCut r = Gcut (r - 0.65) * Gcut (1 - r) := by
  have e1 : (0.7 : ℝ) - r = 1 / 20 - (r - 0.65) := by norm_num; ring
  have e2 : r - (0.95 : ℝ) = 1 / 20 - (1 - r) := by norm_num; ring
  unfold chiCut Gcut
  rw [e1, e2]

lemma chiCut_nonneg (r : ℝ) : 0 ≤ chiCut r := by
  rw [chiCut_eq]
  exact mul_nonneg (Gcut_nonneg _) (Gcut_nonneg _)

lemma chiCut_le_one (r : ℝ) : chiCut r ≤ 1 := by
  rw [chiCut_eq]
  exact mul_le_one₀ (Gcut_le_one _) (Gcut_nonneg _) (Gcut_le_one _)

lemma chiCut_of_le {r : ℝ} (h : r ≤ 0.65) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (by linarith), zero_mul]

/-- `χ(r) ≤ C (r − r₀)²` at a zero `r₀` of `χ`. -/
lemma chiCut_le_sq_of_zero {r₀ r : ℝ} (h0 : chiCut r₀ = 0) : chiCut r ≤ Cg * (r - r₀) ^ 2 := by
  rw [chiCut_eq] at h0
  have hCg := Cg_pos
  rcases mul_eq_zero.1 h0 with h | h
  · have hr0 : r₀ ≤ 0.65 := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < r₀ - 0.65)).ne' h
    have h1 : chiCut r ≤ Gcut (r - 0.65) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_right (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : r - 0.65 ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ r - 0.65 := (not_le.1 hr).le
      have h2 : (r - 0.65) ^ 2 ≤ (r - r₀) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))
  · have hr0 : 1 ≤ r₀ := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < 1 - r₀)).ne' h
    have h1 : chiCut r ≤ Gcut (1 - r) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_left (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : 1 - r ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ 1 - r := (not_le.1 hr).le
      have h2 : (1 - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have h3 : (1 - r) ^ 2 ≤ (r₀ - r) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
        have h4 : (r₀ - r) ^ 2 = (r - r₀) ^ 2 := by ring
        rw [← h4]
        exact h3
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Feat ====================

section

/-!
# The features as pure tensors

Zhou, Suzuki, arXiv:2611.05813, §4.1 (15)–(16): the feature `Φ_{j,p}(x) = √n a_{j,p} C_j(x)
ψ_j(x)^{⊗p}` lives in block `(j, p)` of the coefficient space, where it is a multiple of the pure
tensor whose slot `m` carries the direction of the block of `x` at the level of `m`
(`blockProj_feat_self`).

* `quad_vanish`: if `‖Λ (T y')‖ ≤ C ‖y' − y‖²` near `y` for a continuous linear `Λ`, then `Λ`
  annihilates `T y` and every `D_v T (y)` (the derivative being `0` by convention when `T` is not
  differentiable at `y`). This replaces explicit formulas for the derivatives of the features.
* `feat_zero_of_Ccut`: at a zero of the cutoff, the feature and its derivatives vanish
  (first step of the proof of Lemma 5.8, p. 43).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Sums in Euclidean spaces -/

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, x k * x k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma inner_eq_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real v u
  rw [hu, hv, real_inner_comm] at h
  linarith

lemma norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) := inv_sub_inv hvn.ne' hun.ne'
    have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    rw [e2, abs_div, abs_of_pos (mul_pos hvn hun), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hvn hun) hun]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hvn hun).le]
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (v - u)‖ + ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by rw [h2]; linarith
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

variable {n : ℕ}

/-! ## Blocks and directions -/

lemma blk_apply (x : Point (dn n)) (l : Lvl n) (a : Fin n) :
    blk x l a = x (finProdFinEquiv (l, a)) := rfl

lemma blk_sub (x y : Point (dn n)) (l : Lvl n) : blk (x - y) l = blk x l - blk y l := by
  ext a
  show (x - y) (finProdFinEquiv (l, a)) = x (finProdFinEquiv (l, a)) - y (finProdFinEquiv (l, a))
  rfl

lemma norm_blk_le (x : Point (dn n)) (l : Lvl n) : ‖blk x l‖ ≤ ‖x‖ := by
  have h : ‖blk x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have h1 : ∑ k : Fin (dn n), x k * x k =
        ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
      (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
    rw [h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun l' : Lvl n => ∑ a, x (finProdFinEquiv (l', a)) * x (finProdFinEquiv (l', a)))
      (fun l' _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ l)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_blk_sub_le (x y : Point (dn n)) (l : Lvl n) : ‖blk y l - blk x l‖ ≤ ‖y - x‖ := by
  rw [← blk_sub]
  exact norm_blk_le _ _

lemma norm_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) : ‖dir x l‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_dir_le (x : Point (dn n)) (l : Lvl n) : ‖dir x l‖ ≤ 1 := by
  by_cases h : blk x l = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir h).le

lemma norm_dir_sub_le {x y : Point (dn n)} {l : Lvl n} (hx : blk x l ≠ 0) (hy : blk y l ≠ 0) :
    ‖dir y l - dir x l‖ ≤ 2 * ‖y - x‖ / ‖blk x l‖ :=
  (norm_normalize_sub_le hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_blk_sub_le x y l) zero_le_two) (norm_nonneg _))

/-- The direction of level `l`, as a function of the coordinate. -/
noncomputable def uvec (x : Point (dn n)) (l : ℕ) : Fin n → ℝ := fun c => extendDirs (dir x) l c

lemma uvec_of_lt (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (c : Fin n) :
    uvec x l c = dir x ⟨l, hl⟩ c := by
  unfold uvec extendDirs
  rw [dif_pos hl]

lemma sum_uvec_mul (x y : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) :
    ∑ c, uvec x l c * uvec y l c = ⟪dir x ⟨l, hl⟩, dir y ⟨l, hl⟩⟫ := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [uvec_of_lt x hl, uvec_of_lt y hl]

lemma uvec_isUnitVec (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (hx : blk x ⟨l, hl⟩ ≠ 0) :
    IsUnitVec (uvec x l) := by
  unfold IsUnitVec
  rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq, norm_dir hx, one_pow]

lemma sum_uvec_sq_le (x : Point (dn n)) (l : ℕ) : ∑ c, uvec x l c * uvec x l c ≤ 1 := by
  by_cases hl : l < hh n + 1
  · rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_dir_le _ _)
  · have h : ∀ c, uvec x l c = 0 := fun c => by
      unfold uvec extendDirs
      rw [dif_neg hl]
      rfl
    simp [h]

/-! ## The blocks of the coefficient space -/

/-- The component of a coefficient vector in block `(j, p)`. -/
noncomputable def blockProj (j : Lvl n) (p : Deg n) :
    Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n where
  toFun X := WithLp.toLp 2 fun ι => X ⟨(j, p), ι⟩
  map_add' X Y := by
    ext ι
    simp
  map_smul' r X := by
    ext ι
    simp

lemma blockProj_apply (j : Lvl n) (p : Deg n) (X : Coef n) (ι : Fin (p.1 * S n j) → Fin n) :
    blockProj j p X ι = X ⟨(j, p), ι⟩ := rfl

/-- The directions carried by the slots of block `(j, p)` at the point `x`. -/
noncomputable def vfield (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Fin (p.1 * S n j) → Fin n → ℝ := fun m => uvec x (lvl j p m)

/-- In its own block the feature is a multiple of a pure tensor. -/
lemma blockProj_feat_self (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    blockProj j p (feat j p x) =
      (Real.sqrt n * aa n j p * Ccut j x) • pureT (vfield j p x) := by
  ext ι
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, pureT_apply]
  simp [feat, tensorPow, vfield, uvec, lvl]

lemma blockProj_feat_ne {j j' : Lvl n} {p p' : Deg n} (h : (j', p') ≠ (j, p))
    (x : Point (dn n)) : blockProj j' p' (feat j p x) = 0 := by
  ext ι
  rw [blockProj_apply]
  simp [feat, h]

lemma inner_eq_sum_blocks (X Y : Coef n) :
    ⟪X, Y⟫ = ∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫ := by
  rw [inner_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_ten]
  rfl

lemma norm_sq_eq_sum_blocks (X : Coef n) :
    ‖X‖ ^ 2 = ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_blocks]
  exact Finset.sum_congr rfl fun b _ => real_inner_self_eq_norm_sq _

lemma norm_pureT_le_one {M : Type*} [Fintype M] [DecidableEq M] {v : M → Fin n → ℝ}
    (hv : ∀ m, ∑ c, v m c * v m c ≤ 1) : ‖pureT v‖ ≤ 1 := by
  have h : ‖pureT v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_le_one (fun m _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (fun m _ => hv m)
  have h0 := norm_nonneg (pureT v)
  nlinarith

lemma norm_feat_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖feat j p x‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
  have h1 : ‖feat j p x‖ ^ 2 = ‖blockProj j p (feat j p x)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (j, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, norm_zero]
    simp
  have h2 : ‖blockProj j p (feat j p x)‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
    rw [blockProj_feat_self, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pureT_le_one fun m => sum_uvec_sq_le x _)
  have h3 : ‖feat j p x‖ ^ 2 ≤ (Real.sqrt n * |aa n j p| * |Ccut j x|) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (by positivity)

/-! ## The cutoff `C_j` -/

lemma Ccut_nonneg (j : Lvl n) (x : Point (dn n)) : 0 ≤ Ccut j x :=
  Finset.prod_nonneg fun _ _ => chiCut_nonneg _

lemma Ccut_le_factor (j : Lvl n) (x : Point (dn n)) {l : Lvl n} (hl : j ≤ l) :
    Ccut j x ≤ chiCut (‖blk x l‖ / Real.sqrt n) := by
  unfold Ccut
  have hm : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l') := by simp [hl]
  rw [← Finset.mul_prod_erase _ _ hm]
  exact mul_le_of_le_one_right (chiCut_nonneg _)
    (Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _))

lemma factor_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : chiCut (‖blk x l‖ / Real.sqrt n) ≠ 0 := by
  intro h0
  apply h
  unfold Ccut
  exact Finset.prod_eq_zero
    (by simp [hl] : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l')) h0

lemma blk_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : blk x l ≠ 0 := by
  intro h0
  apply factor_ne_zero_of_Ccut_ne h hl
  rw [h0, norm_zero, zero_div]
  exact chiCut_of_le (by norm_num)

lemma Ccut_ne_of_le {i j : Lvl n} (hji : j ≤ i) {x : Point (dn n)} (h : Ccut j x ≠ 0) :
    Ccut i x ≠ 0 := by
  unfold Ccut
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact factor_ne_zero_of_Ccut_ne h (hji.trans (Finset.mem_filter.1 hl).2)

/-! ## Vanishing to second order -/

/-- If `Λ ∘ T` is of second order at `y`, then `Λ` annihilates `T y` and the derivatives of `T`
at `y`. -/
lemma quad_vanish {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E → F) (Λ : F →L[ℝ] G) (y : E) (C : ℝ)
    (h : ∀ᶠ y' in nhds y, ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2) :
    Λ (T y) = 0 ∧ ∀ v, Λ (fderiv ℝ T y v) = 0 := by
  have h0 : Λ (T y) = 0 := by
    have h1 := h.self_of_nhds
    simpa using h1
  refine ⟨h0, fun v => ?_⟩
  by_cases hd : DifferentiableAt ℝ T y
  · have h1 : HasFDerivAt (⇑Λ ∘ T) (Λ.comp (fderiv ℝ T y)) y :=
      Λ.hasFDerivAt.comp y hd.hasFDerivAt
    have h2 : HasFDerivAt (⇑Λ ∘ T) (0 : E →L[ℝ] G) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hball : ∀ᶠ y' in nhds y, ‖y' - y‖ < ε / (|C| + 1) := by
        have hmem : Metric.ball y (ε / (|C| + 1)) ∈ nhds y :=
          Metric.ball_mem_nhds y (by positivity)
        filter_upwards [hmem] with y' hy'
        rwa [Metric.mem_ball, dist_eq_norm] at hy'
      filter_upwards [h, hball] with y' hy' hb
      show ‖Λ (T y') - Λ (T y) - 0‖ ≤ ε * ‖y' - y‖
      rw [h0, sub_zero, sub_zero]
      have e : (|C| + 1) * (ε / (|C| + 1)) = ε := by
        field_simp
      have h3 : |C| * ‖y' - y‖ ≤ ε := by
        calc |C| * ‖y' - y‖ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
              mul_le_mul (by linarith) hb.le (norm_nonneg _) (by positivity)
          _ = ε := e
      calc ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2 := hy'
        _ ≤ |C| * ‖y' - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = |C| * ‖y' - y‖ * ‖y' - y‖ := by ring
        _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : E →L[ℝ] G => L v) h3
    simpa using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- At a zero of the cutoff `C_j` the feature `Φ_{j,p}` and its derivatives vanish. -/
lemma feat_zero_of_Ccut (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y = 0) :
    feat j p y = 0 ∧ ∀ v, fderiv ℝ (feat j p) y v = 0 := by
  have hq := quad_vanish (feat j p) (ContinuousLinearMap.id ℝ (Coef n)) y
    (Real.sqrt n * |aa n j p| * (Cg / n)) (Filter.Eventually.of_forall fun y' => ?_)
  · simpa using hq
  rw [ContinuousLinearMap.id_apply]
  have h1 := norm_feat_le j p y'
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul] at h1 ⊢
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Ccut at hy
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 hy
  have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
  have h2 : Ccut j y' ≤ Cg / n * ‖y' - y‖ ^ 2 := by
    have h3 := (Ccut_le_factor j y' hjl).trans (chiCut_le_sq_of_zero hl0)
    have h4 : (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 ≤ ‖y' - y‖ ^ 2 / n := by
      rw [← sub_div, div_pow, Real.sq_sqrt hnpos.le]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have h5 : |‖blk y' l‖ - ‖blk y l‖| ≤ ‖y' - y‖ :=
        (abs_norm_sub_norm_le _ _).trans (norm_blk_sub_le y y' l)
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs] at h6
    calc Ccut j y' ≤ Cg * (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 := h3
      _ ≤ Cg * (‖y' - y‖ ^ 2 / n) := mul_le_mul_of_nonneg_left h4 Cg_pos.le
      _ = Cg / n * ‖y' - y‖ ^ 2 := by ring
  rw [abs_of_nonneg (Ccut_nonneg j y')] at h1
  calc ‖feat j p y'‖ ≤ Real.sqrt n * |aa n j p| * Ccut j y' := h1
    _ ≤ Real.sqrt n * |aa n j p| * (Cg / n * ‖y' - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Smooth ====================

section

/-!
# Smoothness of the features (Lemmas 4.1 and 4.3)

Zhou, Suzuki, arXiv:2611.05813, §4.1–4.2: the cutoff `C_i` and the features `Φ_{i,p}` are smooth
functions of the point, and the field `H_i(x) = ⟨Ξ, Φ_i(x)⟩` is a linear function of the
coefficients with `⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩` (Lemma 4.3).

The feature is smooth on the open set where the blocks `x_i, …, x_h` are nonzero, as a product of
smooth functions, and vanishes identically near a point with a zero block, because `χ = 0` on
`[0, 0.65]`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## The fixed smooth functions -/

lemma bumpRho_eq : bumpRho = expNegInvGlue := by
  funext t
  unfold bumpRho expNegInvGlue
  by_cases h : 0 < t
  · rw [if_pos h, if_neg (not_le.2 h)]
    congr 1
    rw [neg_div, one_div]
  · rw [if_neg h, if_pos (not_lt.1 h)]

lemma contDiff_bumpRho : ContDiff ℝ ∞ bumpRho := by
  rw [bumpRho_eq]
  exact expNegInvGlue.contDiff

lemma contDiff_Gcut : ContDiff ℝ ∞ Gcut := by
  have h : Gcut = fun a => bumpRho a / (bumpRho a + bumpRho (1 / 20 - a)) := rfl
  rw [h]
  refine ContDiff.div contDiff_bumpRho
    (contDiff_bumpRho.add (contDiff_bumpRho.comp (contDiff_const.sub contDiff_id))) fun a => ?_
  by_cases ha : 0 < a
  · exact (add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (bumpRho_nonneg _)
      (bumpRho_pos (by linarith [not_lt.1 ha]))).ne'

lemma contDiff_chiCut : ContDiff ℝ ∞ chiCut := by
  have h : chiCut = fun r => Gcut (r - 0.65) * Gcut (1 - r) := funext chiCut_eq
  rw [h]
  exact (contDiff_Gcut.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_Gcut.comp (contDiff_const.sub contDiff_id))

variable {n : ℕ}

/-! ## Blocks, the cutoff and the directions -/

/-- `x ↦ x_l` as a continuous linear map. -/
noncomputable def blkL (l : Lvl n) : Point (dn n) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => blk x l
      map_add' := fun x y => by
        ext a
        show (x + y) (finProdFinEquiv (l, a)) =
          x (finProdFinEquiv (l, a)) + y (finProdFinEquiv (l, a))
        rfl
      map_smul' := fun r x => by
        ext a
        show (r • x) (finProdFinEquiv (l, a)) = r * x (finProdFinEquiv (l, a))
        rfl }

lemma blkL_apply (l : Lvl n) (x : Point (dn n)) : blkL l x = blk x l := rfl

lemma contDiff_blk (l : Lvl n) : ContDiff ℝ ∞ fun x : Point (dn n) => blk x l :=
  (blkL l).contDiff

/-- Near a point with a zero block the cutoff of that block vanishes. -/
lemma eventually_chiCut_blk_eq_zero {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, chiCut (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact chiCut_of_le (by norm_num)
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (0.65 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine chiCut_of_le ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_chiCut_blk (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => chiCut (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_chiCut_blk_eq_zero h)
  · exact contDiff_chiCut.contDiffAt.comp x
      ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-- The cutoff `C_j` is smooth. -/
theorem contDiff_Ccut (j : Lvl n) : ContDiff ℝ ∞ (Ccut j) := by
  have h : Ccut j = fun x : Point (dn n) => ∏ l ∈ Finset.univ.filter (fun l : Lvl n => j ≤ l),
      chiCut (‖blk x l‖ / Real.sqrt n) := rfl
  rw [h]
  exact contDiff_prod fun l _ => contDiff_chiCut_blk l

/-- Near a point with a zero block of level `≥ j` the cutoff `C_j` vanishes. -/
lemma eventually_Ccut_eq_zero {j : Lvl n} {x : Point (dn n)} {l : Lvl n} (hl : j ≤ l)
    (h : blk x l = 0) : ∀ᶠ x' in nhds x, Ccut j x' = 0 := by
  filter_upwards [eventually_chiCut_blk_eq_zero h] with x' hx'
  exact le_antisymm ((Ccut_le_factor j x' hl).trans hx'.le) (Ccut_nonneg j x')

lemma contDiffAt_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) :
    ContDiffAt ℝ ∞ (fun x' : Point (dn n) => dir x' l) x := by
  have hb : ContDiffAt ℝ ∞ (fun x' : Point (dn n) => blk x' l) x := (contDiff_blk l).contDiffAt
  exact ((hb.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hb

/-! ## The features -/

/-- **Lemma 4.1 for the features.** `Φ_{i,p}` is smooth. -/
theorem contDiff_feat (i : Lvl n) (p : Deg n) : ContDiff ℝ ∞ (feat i p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ l : Lvl n, i ≤ l → blk x l ≠ 0
  · rw [contDiffAt_euclidean]
    rintro ⟨⟨j', p'⟩, ι⟩
    by_cases hb : (j', p') = (i, p)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun x' =>
          Real.sqrt n * aa n j' p' * Ccut j' x' *
            ∏ m : Fin (p'.1 * S n j'), extendDirs (dir x')
              ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m) := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_pos hb]
        rfl
      rw [hc]
      have hji : j' = i := (Prod.ext_iff.1 hb).1
      refine (contDiffAt_const.mul (contDiff_Ccut j').contDiffAt).mul
        (contDiffAt_prod fun m _ => ?_)
      have hL : lvl j' p' m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j' p' m)
      have hf : (fun x' : Point (dn n) => extendDirs (dir x')
          ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m)) =
          fun x' => dir x' ⟨lvl j' p' m, hL⟩ (ι m) := by
        funext x'
        unfold extendDirs
        rw [dif_pos (show (j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j') < hh n + 1 from hL)]
        rfl
      rw [hf]
      have hle : i ≤ (⟨lvl j' p' m, hL⟩ : Lvl n) := by
        rw [← hji]
        exact le_lvl j' p' m
      exact contDiffAt_euclidean.1 (contDiffAt_dir (hx _ hle)) (ι m)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun _ => 0 := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_neg hb]
      rw [hc]
      exact contDiffAt_const
  · obtain ⟨l, hl'⟩ := not_forall.1 hx
    obtain ⟨hl, h0'⟩ := Classical.not_imp.1 hl'
    have h0 : blk x l = 0 := not_not.1 h0'
    have hev : feat i p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [eventually_Ccut_eq_zero hl h0] with x' hx'
      exact (feat_zero_of_Ccut i p hx').1
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma differentiable_feat (i : Lvl n) (p : Deg n) : Differentiable ℝ (feat i p) :=
  (contDiff_feat i p).differentiable (by simp)

theorem contDiff_featLevel (i : Lvl n) : ContDiff ℝ ∞ (featLevel i) := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_feat i p

lemma differentiable_featLevel (i : Lvl n) : Differentiable ℝ (featLevel i) :=
  (contDiff_featLevel i).differentiable (by simp)

lemma fderiv_featLevel (i : Lvl n) (y v : Point (dn n)) :
    fderiv ℝ (featLevel i) y v = ∑ p : Deg n, fderiv ℝ (feat i p) y v := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h, fderiv_fun_sum fun p _ => (differentiable_feat i p) y]
  simp

/-! ## The field -/

/-- **Lemma 4.3.** The field of level `i` is differentiable in the point, with
`⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩`. -/
theorem inner_gradient_field (Ξ : Coef n) (i : Lvl n) (y v : Point (dn n)) :
    ⟪gradient (field Ξ i) y, v⟫ = ⟪Ξ, fderiv ℝ (featLevel i) y v⟫ := by
  have hΦ : HasFDerivAt (featLevel i) (fderiv ℝ (featLevel i) y) y :=
    (differentiable_featLevel i y).hasFDerivAt
  have hf : HasFDerivAt (field Ξ i) ((innerSL ℝ Ξ).comp (fderiv ℝ (featLevel i) y)) y :=
    (innerSL ℝ Ξ).hasFDerivAt.comp y hΦ
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hf.fderiv]
  rfl

lemma differentiable_field (Ξ : Coef n) (i : Lvl n) : Differentiable ℝ (field Ξ i) := fun y =>
  ((innerSL ℝ Ξ).hasFDerivAt.comp y
    (differentiable_featLevel i y).hasFDerivAt).differentiableAt

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Gate.Cuts ====================

section

/-!
# The fixed cutoff functions of the gate (footnotes 2–5) and the sign of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1, footnotes 2–5 (pp. 24–25): the radial cutoff `χ`, the odd
truncation `phi`, the gate's radial cutoff `J` and the energy-error cutoff `g` are all built from
`ϱ(t) = e^{-1/t}` through the ratio `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`. This file records where they
vanish, where they equal one, and that they are smooth. It also records `τ > 0` and `β_i > 0`.
-/

open scoped ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

/-! ## The ratio `G(a, b)` -/

/-- `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`, the common form of the factors of `χ`, `J`, `g` and of the
integrand of `phi`. -/
noncomputable def G2 (a b : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho b)

lemma G2_nonneg (a b : ℝ) : 0 ≤ G2 a b :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_le_one (a b : ℝ) : G2 a b ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg b))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_of_nonpos {a : ℝ} (h : a ≤ 0) (b : ℝ) : G2 a b = 0 := by
  unfold G2
  rw [bumpRho_of_nonpos h, zero_div]

lemma G2_eq_one {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) : G2 a b = 1 := by
  unfold G2
  rw [bumpRho_of_nonpos hb, add_zero, div_self (bumpRho_pos ha).ne']

lemma G2_den_pos {a b : ℝ} (h : 0 < a + b) : 0 < bumpRho a + bumpRho b := by
  by_cases ha : 0 < a
  · exact add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg b)
  · exact add_pos_of_nonneg_of_pos (bumpRho_nonneg a) (bumpRho_pos (by linarith [not_lt.1 ha]))

lemma contDiffAt_G2 {f g : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) (hg : ContDiffAt ℝ ∞ g r)
    (h : 0 < f r + g r) : ContDiffAt ℝ ∞ (fun s => G2 (f s) (g s)) r := by
  have hf' : ContDiffAt ℝ ∞ (fun s => bumpRho (f s)) r := contDiff_bumpRho.contDiffAt.comp r hf
  have hg' : ContDiffAt ℝ ∞ (fun s => bumpRho (g s)) r := contDiff_bumpRho.contDiffAt.comp r hg
  exact hf'.div (hf'.add hg') (G2_den_pos h).ne'

lemma contDiff_G2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ r, 0 < f r + g r) : ContDiff ℝ ∞ fun s => G2 (f s) (g s) :=
  contDiff_iff_contDiffAt.2 fun r => contDiffAt_G2 hf.contDiffAt hg.contDiffAt (h r)

/-! ## The gate's radial cutoff `J` and the cutoff `χ` -/

lemma Jcut_eq (r : ℝ) : Jcut r = G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl

lemma Jcut_nonneg (r : ℝ) : 0 ≤ Jcut r := by
  rw [Jcut_eq]
  exact mul_nonneg (G2_nonneg _ _) (G2_nonneg _ _)

lemma Jcut_le_one (r : ℝ) : Jcut r ≤ 1 := by
  rw [Jcut_eq]
  exact mul_le_one₀ (G2_le_one _ _) (G2_nonneg _ _) (G2_le_one _ _)

lemma Jcut_of_le {r : ℝ} (h : r ≤ 0.725) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (by linarith), zero_mul]

/-- `J` is supported in `(0.725, 0.925)`. -/
lemma Jcut_ne_zero_imp {r : ℝ} (h : Jcut r ≠ 0) : 0.725 < r ∧ r < 0.925 := by
  rw [Jcut_eq] at h
  constructor
  · by_contra hc
    exact h (by rw [G2_of_nonpos (by linarith [not_lt.1 hc]), zero_mul])
  · by_contra hc
    exact h (by rw [G2_of_nonpos (a := 0.925 - r) (by linarith [not_lt.1 hc]), mul_zero])

lemma contDiff_Jcut : ContDiff ℝ ∞ Jcut := by
  have h : Jcut = fun r => G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl
  rw [h]
  exact (contDiff_G2 (f := fun r : ℝ => r - 0.725) (g := fun r : ℝ => 0.75 - r)
      (contDiff_id.sub contDiff_const) (contDiff_const.sub contDiff_id)
      (fun r => by show (0 : ℝ) < r - 0.725 + (0.75 - r); linarith)).mul
    (contDiff_G2 (f := fun r : ℝ => 0.925 - r) (g := fun r : ℝ => r - 0.9)
      (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
      (fun r => by show (0 : ℝ) < 0.925 - r + (r - 0.9); linarith))

/-- `χ = 1` on `[0.7, 0.95]`. -/
lemma chiCut_eq_one {r : ℝ} (h1 : 0.7 ≤ r) (h2 : r ≤ 0.95) : chiCut r = 1 := by
  unfold chiCut
  rw [bumpRho_of_nonpos (by linarith : (0.7 : ℝ) - r ≤ 0),
    bumpRho_of_nonpos (by linarith : r - (0.95 : ℝ) ≤ 0), add_zero, add_zero,
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < r - 0.65)).ne',
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < 1 - r)).ne', mul_one]

/-! ## The energy-error cutoff `g` -/

lemma gCut_eq (t : ℝ) : gCut t = G2 (1 - t) (t - 1 / 2) := rfl

lemma gCut_nonneg (t : ℝ) : 0 ≤ gCut t := G2_nonneg _ _

lemma gCut_le_one (t : ℝ) : gCut t ≤ 1 := G2_le_one _ _

/-- `g` vanishes on `[1, ∞)`. -/
lemma lt_one_of_gCut_ne_zero {t : ℝ} (h : gCut t ≠ 0) : t < 1 := by
  by_contra hc
  exact h (G2_of_nonpos (by linarith [not_lt.1 hc]) _)

/-- `g = 1` on `(-∞, 1/2]`. -/
lemma gCut_eq_one {t : ℝ} (h : t ≤ 1 / 2) : gCut t = 1 :=
  G2_eq_one (by linarith) (by linarith)

lemma contDiff_gCut : ContDiff ℝ ∞ gCut := by
  have h : gCut = fun t => G2 (1 - t) (t - 1 / 2) := rfl
  rw [h]
  exact contDiff_G2 (f := fun t : ℝ => 1 - t) (g := fun t : ℝ => t - 1 / 2)
    (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
    (fun t => by show (0 : ℝ) < 1 - t + (t - 1 / 2); linarith)

/-! ## The truncation `phi` and the energy truncation `U_i` -/

/-- The integrand of `phi`. -/
noncomputable def phiD (s : ℝ) : ℝ := G2 (2 - |s|) (|s| - 1)

lemma contDiff_phiD : ContDiff ℝ ∞ phiD := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s| < 1
  · have hev : phiD =ᶠ[nhds s] fun _ => 1 := by
      have hopen : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hs] with u hu
      have hu' : |u| < 1 := hu
      exact G2_eq_one (by linarith) (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by simp)
    have habs : ContDiffAt ℝ ∞ (fun u : ℝ => |u|) s := contDiffAt_abs hs0
    exact contDiffAt_G2 (f := fun u : ℝ => 2 - |u|) (g := fun u : ℝ => |u| - 1)
      (contDiffAt_const.sub habs) (habs.sub contDiffAt_const)
      (by show (0 : ℝ) < 2 - |s| + (|s| - 1); linarith)

lemma hasDerivAt_phiTrunc (t : ℝ) : HasDerivAt phiTrunc (phiD t) t := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `phi` is smooth. -/
lemma contDiff_phiTrunc : ContDiff ℝ ∞ phiTrunc := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_phiTrunc t).differentiableAt, ?_⟩
  have hd : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv
  rw [hd]
  exact contDiff_phiD

/-- `U_i` is smooth. -/
lemma contDiff_Ucut (c : Consts) (n i : ℕ) : ContDiff ℝ ∞ (Ucut c n i) := by
  have h : Ucut c n i = fun s : ℝ => (n : ℝ) * beta c n i ^ 2 / lamN c n *
      phiTrunc (lamN c n * s / ((n : ℝ) * beta c n i)) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_phiTrunc.comp ((contDiff_const.mul contDiff_id).div_const _))

/-! ## The sign of the parameters -/

lemma one_le_PP (n : ℕ) : (1 : ℝ) ≤ (PP n : ℝ) := by
  have h : 1 ≤ QQ n ^ 64 := Nat.one_le_pow _ _ (QQ_pos n)
  exact_mod_cast h

lemma tau_pos (n : ℕ) : 0 < tau n := by
  unfold tau
  have h : 0 < Real.log (2 * PP n) := Real.log_pos (by linarith [one_le_PP n])
  positivity

/-- `β_i > 0`. -/
lemma beta_pos (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hlam : 0 < c.lam) (n i : ℕ) :
    0 < beta c n i := by
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη (div_pos hlam (by positivity))
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hρ : ∀ j, 1 + DD c n j / (c.eta * lamN c n) ≤
      1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := fun j => by
    have h1 := div_le_div_of_nonneg_right (DD_le c hCg n j).2 hθ0.le
    linarith
  have hρ0 : 0 < 1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := by
    have h1 := hρ 0
    have h2 := div_pos (hD 0) hθ0
    linarith
  exact lt_of_lt_of_le (div_pos hθ0 (pow_pos hρ0 i)) (beta_ge c n rfl hθ0 hD hρ i)

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Degs ====================

section

/-!
# The degree set and the amplitudes `a_{i,p}`

Zhou, Suzuki, arXiv:2611.05813, (14) and (61) (pp. 24, 56): the degree set `{4, 6, …, P}` is
nonempty, its elements lie in `[4, P]`, and `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

lemma four_mem_degs (n : ℕ) : 4 ∈ degs n := by
  unfold degs
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, le_refl 4, ⟨2, rfl⟩⟩
  have h : 2 ^ 64 ≤ PP n := by
    unfold PP
    exact Nat.pow_le_pow_left (two_le_QQ n) 64
  have h4 : (4 : ℕ) ≤ 2 ^ 64 := by norm_num
  omega

instance degNonempty (n : ℕ) : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩

lemma deg_bounds {n : ℕ} (p : Deg n) : 4 ≤ p.1 ∧ p.1 ≤ PP n := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, by omega⟩

/-- `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aa_ge (n : ℕ) (i : Lvl n) (p : Deg n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aa n i p := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - i + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  have hScast : (S n i : ℝ) = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := by
    unfold S
    rw [hm]
    push_cast
    rfl
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hScast] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  obtain ⟨hp4, hpP⟩ := deg_bounds p
  have hp0 : (0 : ℝ) < (p.1 : ℝ) := by
    have : (4 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp4
    linarith
  have hpQ : (p.1 : ℝ) ≤ (QQ n : ℝ) ^ 64 := by
    rw [← PP_cast]
    exact_mod_cast hpP
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  have hY1 : (1 : ℝ) ≤ (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := one_le_pow₀ hQ1
  have hprod : (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    calc (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)
        ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) :=
          mul_le_mul hmQ hL hL0.le (by linarith)
      _ = (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by ring
  have hsq0 : 0 < Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) hL0)
  have hsq : Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hS0 : (0 : ℝ) < (S n i : ℝ) := by linarith
  unfold aa
  rw [← hm]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (p.1 : ℝ) ^ 4 * (S n i : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))
      ≤ ((QQ n : ℝ) ^ 64) ^ 4 * ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 2 *
          (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
        gcongr
    _ = (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by ring

/-- `min_p a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aMin_ge (n : ℕ) (i : Lvl n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aMin n i :=
  le_ciInf fun p => aa_ge n i p

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Basics ====================

section

/-!
# Basic facts used throughout §6 and §7

Zhou, Suzuki, arXiv:2611.05813: the shell `R` is a Borel set, the coefficient law is a probability
measure, the gate's radial cutoff equals one on `[0.75, 0.9]`, and two estimates for large `n`
(`h + 1 ≤ Q`, and the bound `2 (h+1) P e^{-n} ≤ 4/n` for Proposition 4.2 (1)).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

lemma measurableSet_shell (n : ℕ) : MeasurableSet (shell n) := by
  have h : shell n = Set.iInter fun j : Lvl n =>
      {x : Point (dn n) | 0.75 * Real.sqrt n ≤ ‖blk x j‖ ∧ ‖blk x j‖ ≤ 0.9 * Real.sqrt n} := by
    ext x
    simp only [shell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun j => ?_
  have hc : Continuous fun x : Point (dn n) => ‖blk x j‖ := (contDiff_blk j).continuous.norm
  exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).measurableSet

lemma isProbabilityMeasure_mu (n : ℕ) : IsProbabilityMeasure (mu n) := by
  unfold mu
  infer_instance

lemma hh_add_one_le_QQ (n : ℕ) : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  have h : hh n + 1 ≤ QQ n := by
    unfold QQ
    exact (Nat.lt_two_pow_self (n := hh n + 1)).le
  exact_mod_cast h

lemma exp_neg_le_two_div_sq {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 2 / t ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht.le
  rw [Real.exp_neg, inv_eq_one_div]
  have h2 : t ^ 2 / 2 ≤ Real.exp t := by linarith
  have h3 : 1 / Real.exp t ≤ 1 / (t ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) h2
  have e : 1 / (t ^ 2 / 2) = 2 / t ^ 2 := by
    field_simp
  rw [e] at h3
  exact h3

/-- The bound of Proposition 4.2 (1) is at most `4/n` for large `n`. -/
lemma eventually_adm_err_le : ∀ᶠ n : ℕ in atTop,
    2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)) ≤ 4 / (n : ℝ) := by
  filter_upwards [eventually_QQ_pow_le 65 (one_pos : (0 : ℝ) < 1), eventually_ge_atTop 1]
    with n hQ hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.rpow_one] at hQ
  have hQ2 := QQ_two_le n
  have hpoly : ((hh n : ℝ) + 1) * PP n ≤ n := by
    rw [PP_cast]
    calc ((hh n : ℝ) + 1) * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
          mul_le_mul_of_nonneg_right (hh_add_one_le_QQ n) (by positivity)
      _ = (QQ n : ℝ) ^ 65 := by ring
      _ ≤ n := hQ
  have he := exp_neg_le_two_div_sq hn0
  calc 2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ))
      = 2 * (((hh n : ℝ) + 1) * PP n) * Real.exp (-(n : ℝ)) := by ring
    _ ≤ 2 * (n : ℝ) * (2 / (n : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) he (Real.exp_pos _).le
          (by positivity)
    _ = 4 / (n : ℝ) := by
        field_simp
        ring

lemma measurable_dir_lvl (i : Lvl n) : Measurable fun y : Point (dn n) => dir y i := by
  unfold dir
  exact ((contDiff_blk i).continuous.norm.measurable.inv).smul
    (contDiff_blk i).continuous.measurable

/-- The tensor `ψ_i` is a Borel function of the point. -/
lemma measurable_psi (i : Lvl n) : Measurable (psi (n := n) i) := by
  have hcoord : ∀ ι : Fin (S n i) → Fin n, Measurable fun x : Point (dn n) =>
      ∏ m : Fin (S n i), extendDirs (dir x) ((i : ℕ) + slotLevel (KK n) (m : ℕ)) (ι m) := by
    intro ι
    refine Finset.measurable_prod _ fun m _ => ?_
    by_cases h : (i : ℕ) + slotLevel (KK n) (m : ℕ) < hh n + 1
    · have e : (fun x : Point (dn n) =>
          extendDirs (dir x) ((i : ℕ) + slotLevel (KK n) (m : ℕ)) (ι m)) =
          fun x => dir x ⟨(i : ℕ) + slotLevel (KK n) (m : ℕ), h⟩ (ι m) := by
        funext x
        unfold extendDirs
        rw [dif_pos h]
      rw [e]
      exact (EuclideanSpace.proj (ι m)).continuous.measurable.comp (measurable_dir_lvl _)
    · have e : (fun x : Point (dn n) =>
          extendDirs (dir x) ((i : ℕ) + slotLevel (KK n) (m : ℕ)) (ι m)) = fun _ => 0 := by
        funext x
        unfold extendDirs
        rw [dif_neg h]
        rfl
      rw [e]
      exact measurable_const
  have h := (WithLp.measurable_toLp 2 ((Fin (S n i) → Fin n) → ℝ)).comp
    (measurable_pi_iff.2 hcoord)
  exact h

end SampQueryLB.Dev

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

lemma Jcut_eq_one {r : ℝ} (h1 : 0.75 ≤ r) (h2 : r ≤ 0.9) : Jcut r = 1 := by
  rw [Jcut_eq, G2_eq_one (a := r - 0.725) (b := 0.75 - r) (by linarith) (by linarith),
    G2_eq_one (a := 0.925 - r) (b := r - 0.9) (by linarith) (by linarith), mul_one]

variable {n : ℕ}

lemma aa_pos₀ (n : ℕ) (i : Lvl n) (p : Deg n) : 0 < aa n i p := by
  have hQ : (0 : ℝ) < (QQ n : ℝ) := by exact_mod_cast QQ_pos n
  exact lt_of_lt_of_le (by positivity) (aa_ge n i p)

lemma shell_ratio (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (j : Lvl n) :
    0.75 ≤ ‖blk x j‖ / Real.sqrt n ∧ ‖blk x j‖ / Real.sqrt n ≤ 0.9 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨h1, h2⟩ := hx j
  exact ⟨(le_div_iff₀ hs).2 h1, (div_le_iff₀ hs).2 h2⟩

lemma Ccut_eq_one_of_shell (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (i : Lvl n) :
    Ccut i x = 1 := by
  unfold Ccut
  exact Finset.prod_eq_one fun j _ =>
    chiCut_eq_one (by linarith [(shell_ratio hn hx j).1]) (by linarith [(shell_ratio hn hx j).2])

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Rec.Alg ====================

section

/-!
# Algorithms with a fixed number of first-order queries

Zhou, Suzuki, arXiv:2611.05813, §5.1 and §5.4: an algorithm making `q` first-order queries
(`FieldAlg`) and the simulations of one oracle by another.

* A map on `q`-tuples whose `t`-th component depends only on the components before `t` has a
  unique fixed point, reached after `q` iterations from any start (`iterate_fixed`,
  `eq_iterate_of_fixed`).
* The replies of a run are the unique solution of `r_t = (f(y_t), grad f(y_t))`, `y_t` the `t`-th
  query computed from `r` (`replies_fixed`, `replies_eq_of_fixed`).
* **Simulation.** If the reply of `f` at `y` is computed from the seed, `y` and the reply of `g`
  at a point `S(ω, y)`, an algorithm querying `f` is simulated by an algorithm querying `g`, with
  the same output and with queries `S(ω, y_t)` (`simAlg`, `simAlg_output`, `simAlg_queries`).
-/

open MeasureTheory OAI.LogConcaveSampling

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC

/-! ## Fixed points of non-anticipating maps -/

section Fixed

variable {α : Type*} {q : ℕ}

/-- The `t`-th component of `G r` depends only on the components of `r` before `t`. -/
def NonAnt (G : (Fin q → α) → Fin q → α) : Prop :=
  ∀ (t : Fin q) (r r' : Fin q → α), (∀ s, s < t → r s = r' s) → G r t = G r' t

lemma iterate_agree {G : (Fin q → α) → Fin q → α} (hG : NonAnt G) (r0 : Fin q → α) :
    ∀ (m : ℕ) (t : Fin q), (t : ℕ) < m → G^[m + 1] r0 t = G^[m] r0 t := by
  intro m
  induction m with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
    intro t ht
    have e1 : G^[m + 1 + 1] r0 = G (G^[m + 1] r0) := Function.iterate_succ_apply' G (m + 1) r0
    have e2 : G^[m + 1] r0 = G (G^[m] r0) := Function.iterate_succ_apply' G m r0
    calc G^[m + 1 + 1] r0 t = G (G^[m + 1] r0) t := congrFun e1 t
      _ = G (G^[m] r0) t := hG t _ _ fun s hs => ih s (by
          have h : (s : ℕ) < (t : ℕ) := hs
          omega)
      _ = G^[m + 1] r0 t := (congrFun e2 t).symm

/-- After `q` iterations a fixed point is reached. -/
theorem iterate_fixed {G : (Fin q → α) → Fin q → α} (hG : NonAnt G) (r0 : Fin q → α) :
    G (G^[q] r0) = G^[q] r0 := by
  funext t
  have h := iterate_agree hG r0 q t t.2
  rwa [Function.iterate_succ_apply'] at h

/-- The fixed point is unique. -/
theorem eq_iterate_of_fixed {G : (Fin q → α) → Fin q → α} (hG : NonAnt G) (r0 : Fin q → α)
    {r : Fin q → α} (hr : G r = r) : G^[q] r0 = r := by
  have hiter : ∀ (m : ℕ) (t : Fin q), (t : ℕ) < m → G^[m] r0 t = r t := by
    intro m
    induction m with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
    | succ m ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      have h1 : G (G^[m] r0) t = G r t := hG t _ _ fun s hs => ih s (by
        have h : (s : ℕ) < (t : ℕ) := hs
        omega)
      rw [h1, hr]
  funext t
  exact hiter q t t.2

end Fixed

/-! ## The replies of a run -/

section Alg

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-- One round of the oracle of `f` on a vector of replies. -/
noncomputable def roundMap (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O)
    (r : Replies n q) : Replies n q :=
  fun t => (f (A.query t (w, r)), gradient f (A.query t (w, r)))

lemma nonAnt_roundMap (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O) :
    NonAnt (roundMap A f w) := fun t r r' h => by
  unfold roundMap
  rw [A.query_nonanticipating t w r r' h]

/-- The replies of the run solve `r_t = (f(y_t), grad f(y_t))`. -/
theorem replies_fixed (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O) (t : Fin q) :
    A.replies f w t = (f (A.queries f w t), gradient f (A.queries f w t)) := by
  have h := iterate_fixed (nonAnt_roundMap A f w) 0
  exact (congrFun h t).symm

/-- The replies of the run are the only solution. -/
theorem replies_eq_of_fixed (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O)
    {r : Replies n q}
    (hr : ∀ t, r t = (f (A.query t (w, r)), gradient f (A.query t (w, r)))) :
    A.replies f w = r :=
  eq_iterate_of_fixed (nonAnt_roundMap A f w) 0 (funext fun t => (hr t).symm)

/-! ## Measurability of a run for a measurable family of functions -/

section Family

variable {Par : Type*} [MeasurableSpace Par]

lemma measurable_iterate_roundMap (A : FieldAlg n O q) {f : Par → Point (dn n) → ℝ}
    (hf : Measurable fun z : Par × Point (dn n) => (f z.1 z.2, gradient (f z.1) z.2)) :
    ∀ m : ℕ, Measurable fun z : Par × O => (roundMap A (f z.1) z.2)^[m] 0
  | 0 => measurable_const
  | m + 1 => by
      have ih := measurable_iterate_roundMap A hf m
      have h : (fun z : Par × O => (roundMap A (f z.1) z.2)^[m + 1] 0) =
          fun z => roundMap A (f z.1) z.2 ((roundMap A (f z.1) z.2)^[m] 0) :=
        funext fun z => Function.iterate_succ_apply' _ _ _
      rw [h]
      refine measurable_pi_iff.2 fun t => ?_
      have hq : Measurable fun z : Par × O =>
          A.query t (z.2, (roundMap A (f z.1) z.2)^[m] 0) :=
        (A.query_measurable t).comp (measurable_snd.prodMk ih)
      have h2 := hf.comp (measurable_fst.prodMk hq)
      exact h2

/-- The replies are a Borel function of the parameter and the seed. -/
theorem measurable_replies (A : FieldAlg n O q) {f : Par → Point (dn n) → ℝ}
    (hf : Measurable fun z : Par × Point (dn n) => (f z.1 z.2, gradient (f z.1) z.2)) :
    Measurable fun z : Par × O => A.replies (f z.1) z.2 :=
  measurable_iterate_roundMap A hf q

theorem measurable_queries (A : FieldAlg n O q) {f : Par → Point (dn n) → ℝ}
    (hf : Measurable fun z : Par × Point (dn n) => (f z.1 z.2, gradient (f z.1) z.2))
    (t : Fin q) : Measurable fun z : Par × O => A.queries (f z.1) z.2 t :=
  (A.query_measurable t).comp (measurable_snd.prodMk (measurable_replies A hf))

theorem measurable_output (A : FieldAlg n O q) {f : Par → Point (dn n) → ℝ}
    (hf : Measurable fun z : Par × Point (dn n) => (f z.1 z.2, gradient (f z.1) z.2)) :
    Measurable fun z : Par × O => A.output (f z.1) z.2 :=
  A.out_measurable.comp (measurable_snd.prodMk (measurable_replies A hf))

end Family

/-! ## Simulation of one oracle by another -/

/-- A translation of oracles: the point `S(ω, y)` at which the second oracle is queried when
the first is queried at `y`, and the map `T` computing the reply of the first oracle from
`(ω, y)` and the reply of the second. -/
structure Trans (n : ℕ) (O : Type) [MeasurableSpace O] where
  S : O × Point (dn n) → Point (dn n)
  T : O × Point (dn n) × (ℝ × Point (dn n)) → ℝ × Point (dn n)
  S_meas : Measurable S
  T_meas : Measurable T

/-- One step of the reconstruction of the replies of the first oracle. -/
noncomputable def reconMap (A : FieldAlg n O q) (τ : Trans n O) (w : O) (r' : Replies n q)
    (r : Replies n q) : Replies n q :=
  fun t => τ.T (w, A.query t (w, r), r' t)

lemma nonAnt_reconMap (A : FieldAlg n O q) (τ : Trans n O) (w : O) (r' : Replies n q) :
    NonAnt (reconMap A τ w r') := fun t r r₂ h => by
  unfold reconMap
  rw [A.query_nonanticipating t w r r₂ h]

/-- The replies of the first oracle, reconstructed from the replies `r'` of the second. -/
noncomputable def recon (A : FieldAlg n O q) (τ : Trans n O) (w : O) (r' : Replies n q) :
    Replies n q :=
  (reconMap A τ w r')^[q] 0

lemma recon_fixed (A : FieldAlg n O q) (τ : Trans n O) (w : O) (r' : Replies n q) (t : Fin q) :
    recon A τ w r' t = τ.T (w, A.query t (w, recon A τ w r'), r' t) := by
  have h := iterate_fixed (nonAnt_reconMap A τ w r') 0
  exact (congrFun h t).symm

/-- The reconstruction before round `t` uses only the replies before round `t`. -/
lemma recon_agree (A : FieldAlg n O q) (τ : Trans n O) (w : O) {r' r₂ : Replies n q}
    (t : Fin q) (h : ∀ s, s < t → r' s = r₂ s) :
    ∀ s, s < t → recon A τ w r' s = recon A τ w r₂ s := by
  have key : ∀ (m : ℕ) (s : Fin q), (s : ℕ) = m → s < t →
      recon A τ w r' s = recon A τ w r₂ s := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hsm hst
      rw [recon_fixed, recon_fixed A τ w r₂, h s hst]
      have hq : A.query s (w, recon A τ w r') = A.query s (w, recon A τ w r₂) :=
        A.query_nonanticipating s w _ _ fun a ha =>
          ih (a : ℕ) (by
            have h1 : (a : ℕ) < (s : ℕ) := ha
            omega) a rfl (lt_trans ha hst)
      rw [hq]
  intro s hst
  exact key (s : ℕ) s rfl hst

lemma measurable_iterate_reconMap (A : FieldAlg n O q) (τ : Trans n O) :
    ∀ m : ℕ, Measurable fun z : O × Replies n q => (reconMap A τ z.1 z.2)^[m] 0
  | 0 => measurable_const
  | m + 1 => by
      have ih := measurable_iterate_reconMap A τ m
      have h : (fun z : O × Replies n q => (reconMap A τ z.1 z.2)^[m + 1] 0) =
          fun z => reconMap A τ z.1 z.2 ((reconMap A τ z.1 z.2)^[m] 0) :=
        funext fun z => Function.iterate_succ_apply' _ _ _
      rw [h]
      refine measurable_pi_iff.2 fun t => ?_
      have hq : Measurable fun z : O × Replies n q =>
          A.query t (z.1, (reconMap A τ z.1 z.2)^[m] 0) :=
        (A.query_measurable t).comp (measurable_fst.prodMk ih)
      have hr : Measurable fun z : O × Replies n q => z.2 t :=
        (measurable_pi_apply t).comp measurable_snd
      exact τ.T_meas.comp (measurable_fst.prodMk (hq.prodMk hr))

lemma measurable_recon (A : FieldAlg n O q) (τ : Trans n O) :
    Measurable fun z : O × Replies n q => recon A τ z.1 z.2 :=
  measurable_iterate_reconMap A τ q

/-- The algorithm querying the second oracle that simulates `A`. -/
noncomputable def simAlg (A : FieldAlg n O q) (τ : Trans n O) : FieldAlg n O q where
  query := fun t z => τ.S (z.1, A.query t (z.1, recon A τ z.1 z.2))
  out := fun z => A.out (z.1, recon A τ z.1 z.2)
  query_measurable := fun t =>
    τ.S_meas.comp (measurable_fst.prodMk
      ((A.query_measurable t).comp (measurable_fst.prodMk (measurable_recon A τ))))
  out_measurable := A.out_measurable.comp (measurable_fst.prodMk (measurable_recon A τ))
  query_nonanticipating := fun t w r r' h => by
    have hq : A.query t (w, recon A τ w r) = A.query t (w, recon A τ w r') :=
      A.query_nonanticipating t w _ _ (recon_agree A τ w t h)
    show τ.S (w, A.query t (w, recon A τ w r)) = τ.S (w, A.query t (w, recon A τ w r'))
    rw [hq]

/-- **Simulation.** If the reply of `f` at `y` is `T(ω, y, reply of g at S(ω, y))`, the
reconstructed replies of the simulating run are the replies of `A` on `f`. -/
theorem recon_simAlg (A : FieldAlg n O q) (τ : Trans n O) (f g : Point (dn n) → ℝ) (w : O)
    (hfg : ∀ y, (f y, gradient f y) = τ.T (w, y, (g (τ.S (w, y)), gradient g (τ.S (w, y))))) :
    recon A τ w ((simAlg A τ).replies g w) = A.replies f w := by
  refine (replies_eq_of_fixed A f w fun t => ?_).symm
  rw [recon_fixed, hfg, replies_fixed (simAlg A τ) g w t]
  rfl

theorem simAlg_output (A : FieldAlg n O q) (τ : Trans n O) (f g : Point (dn n) → ℝ) (w : O)
    (hfg : ∀ y, (f y, gradient f y) = τ.T (w, y, (g (τ.S (w, y)), gradient g (τ.S (w, y))))) :
    (simAlg A τ).output g w = A.output f w := by
  show A.out (w, recon A τ w ((simAlg A τ).replies g w)) = A.out (w, A.replies f w)
  rw [recon_simAlg A τ f g w hfg]

theorem simAlg_queries (A : FieldAlg n O q) (τ : Trans n O) (f g : Point (dn n) → ℝ) (w : O)
    (hfg : ∀ y, (f y, gradient f y) = τ.T (w, y, (g (τ.S (w, y)), gradient g (τ.S (w, y)))))
    (t : Fin q) : (simAlg A τ).queries g w t = τ.S (w, A.queries f w t) := by
  show τ.S (w, A.query t (w, recon A τ w ((simAlg A τ).replies g w))) =
    τ.S (w, A.query t (w, A.replies f w))
  rw [recon_simAlg A τ f g w hfg]

end Alg

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Tensor.Psi ====================

section

/-!
# The unit tensors `ψ_i` as pure tensors

`ψ_i(x)` is the pure tensor of the block directions of `x`, level `i + l'` appearing `K^{l'}`
times, so `⟨ψ_i(x), ψ_i(y)⟩ = Π_{l'} ⟨u_{i+l'}(x), u_{i+l'}(y)⟩^{K^{l'}}` and `‖ψ_i(x)‖ = 1` where
the radial cutoff `C_i` does not vanish (Zhou, Suzuki, arXiv:2611.05813, §4.1, (14), (28)).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The inner product of two tensors `ψ_i` -/

lemma psi_eq_pureT (i : Lvl n) (x : Point (dn n)) :
    psi i x = pureT (fun m : Fin (S n i) => uvec x ((i : ℕ) + slotLevel (KK n) (m : ℕ))) := rfl

/-- A product over the slots of `ψ_i` of a function of the level. -/
lemma prod_slotLevel (i : Lvl n) (F : ℕ → ℝ) :
    ∏ m : Fin (S n i), F (slotLevel (KK n) (m : ℕ)) =
      ∏ l' : Fin (hh n - i + 1), F l' ^ (KK n ^ (l' : ℕ)) := by
  have hS : ∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ) = S n i :=
    Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  let e : (Σ l' : Fin (hh n - i + 1), Fin (KK n ^ (l' : ℕ))) ≃ Fin (S n i) :=
    finSigmaFinEquiv.trans (finCongr hS)
  have he : ∀ z, ((e z : Fin (S n i)) : ℕ) = sig (KK n) z.1 + z.2 := by
    intro z
    show ((finSigmaFinEquiv z : Fin (∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ))) : ℕ) = _
    rw [finSigmaFinEquiv_apply]
    congr 1
    simp only [Fin.val_castLE]
    exact Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l' _ => ?_
  have h : ∀ c : Fin (KK n ^ (l' : ℕ)),
      F (slotLevel (KK n) ((e ⟨l', c⟩ : Fin (S n i)) : ℕ)) = F l' := by
    intro c
    rw [he, slotLevel_sig_add (one_le_KK n) _ _ c.2]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma inner_psi (i : Lvl n) (x y : Point (dn n)) :
    ⟪psi i x, psi i y⟫ = ∏ l' : Fin (hh n - i + 1),
      (∑ c, uvec x ((i : ℕ) + l') c * uvec y ((i : ℕ) + l') c) ^ (KK n ^ (l' : ℕ)) := by
  rw [psi_eq_pureT, psi_eq_pureT, inner_pureT]
  exact prod_slotLevel i fun l => ∑ c, uvec x ((i : ℕ) + l) c * uvec y ((i : ℕ) + l) c

lemma norm_psi {i : Lvl n} {x : Point (dn n)} (hx : Ccut i x ≠ 0) : ‖psi i x‖ = 1 := by
  rw [psi_eq_pureT]
  refine norm_pureT fun m => ?_
  have h1 : slotLevel (KK n) (m : ℕ) ≤ hh n - i :=
    slotLevel_le _ _ (by rw [← S_eq_sig]; exact m.2)
  have h2 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
  have hl : (i : ℕ) + slotLevel (KK n) (m : ℕ) < hh n + 1 := by omega
  exact uvec_isUnitVec x hl
    (blk_ne_zero_of_Ccut_ne hx (l := ⟨(i : ℕ) + slotLevel (KK n) (m : ℕ), hl⟩)
      (Nat.le_add_right _ _))

/-- A product over the slots of `ψ_i^{⊗p}` of a function of the level is a `p`-th power. -/
lemma prod_lvl (i : Lvl n) (p : Deg n) (F : ℕ → ℝ) :
    ∏ m : Fin (p.1 * S n i), F (lvl i p m) =
      (∏ m' : Fin (S n i), F ((i : ℕ) + slotLevel (KK n) (m' : ℕ))) ^ p.1 := by
  rw [← Equiv.prod_comp (finProdFinEquiv (m := p.1) (n := S n i)), Fintype.prod_prod_type]
  have h : ∀ (a : Fin p.1) (b : Fin (S n i)),
      F (lvl i p (finProdFinEquiv (a, b))) = F ((i : ℕ) + slotLevel (KK n) (b : ℕ)) := by
    intro a b
    unfold lvl
    have e : ((finProdFinEquiv (a, b) : Fin (p.1 * S n i)) : ℕ) % S n i = b := by
      show ((b : ℕ) + S n i * a) % S n i = b
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    rw [e]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Covariance ====================

section

/-!
# The covariance of the features (Lemma 4.4)

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.4 (p. 30): for all points `x`, `y`,

`⟨Φ_{i,p}(x), Φ_{i,p}(y)⟩ = n a_{i,p}² C_i(x) C_i(y) T_i(x, y)^p`,

where `T_i(x, y) = Π_{k ≥ i} ⟨x_k/‖x_k‖, y_k/‖y_k‖⟩^{K^{k−i}} = ⟨ψ_i(x), ψ_i(y)⟩` (`Tcorr_eq_inner_psi`).
Features with different indices are orthogonal (`inner_feat_ne`). Both follow from the form of
the feature in its block, a multiple of a pure tensor.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

lemma inner_dir (x y : Point (dn n)) (k : Lvl n) :
    ⟪dir x k, dir y k⟫ = ⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖) := by
  unfold dir
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_inv_mul, mul_inv, mul_assoc]

/-- `T_i(x, y) = ⟨ψ_i(x), ψ_i(y)⟩`. -/
theorem Tcorr_eq_inner_psi (i : Lvl n) (x y : Point (dn n)) :
    Tcorr i x y = ⟪psi i x, psi i y⟫ := by
  rw [inner_psi]
  unfold Tcorr
  have hi : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
  -- reindex the levels `k ≥ i` by `l' = k − i`
  refine Finset.prod_bij'
    (fun (k : Lvl n) (hk : k ∈ Finset.univ.filter fun k : Lvl n => i ≤ k) =>
      (⟨(k : ℕ) - i, by
        have h1 : (k : ℕ) < hh n + 1 := k.2
        have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
        omega⟩ : Fin (hh n - i + 1)))
    (fun (l' : Fin (hh n - i + 1)) _ =>
      (⟨(i : ℕ) + l', by
        have := l'.2
        omega⟩ : Lvl n))
    (fun _ _ => Finset.mem_univ _)
    (fun l' _ => by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
    (fun k hk => by
      have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
      exact Fin.ext (by simp only []; omega))
    (fun l' _ => Fin.ext (by simp only []; omega))
    (fun k hk => ?_)
  have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
  have hk' : (i : ℕ) + ((k : ℕ) - i) = k := by omega
  have hl : (i : ℕ) + ((k : ℕ) - i) < hh n + 1 := by rw [hk']; exact k.2
  have e : ∑ c, uvec x ((i : ℕ) + ((k : ℕ) - i)) c * uvec y ((i : ℕ) + ((k : ℕ) - i)) c =
      ⟪dir x k, dir y k⟫ := by
    rw [sum_uvec_mul x y hl]
    have hkk : (⟨(i : ℕ) + ((k : ℕ) - i), hl⟩ : Lvl n) = k := Fin.ext hk'
    rw [hkk]
  show _ = (∑ c, uvec x ((i : ℕ) + ((k : ℕ) - i)) c * uvec y ((i : ℕ) + ((k : ℕ) - i)) c) ^
    (KK n ^ ((k : ℕ) - i))
  rw [e, inner_dir]

/-- **Lemma 4.4.** The covariance of the features of one index. -/
theorem inner_feat (i : Lvl n) (p : Deg n) (x y : Point (dn n)) :
    ⟪feat i p x, feat i p y⟫ =
      n * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by
  have h1 : ⟪feat i p x, feat i p y⟫ =
      ⟪blockProj i p (feat i p x), blockProj i p (feat i p y)⟫ := by
    rw [inner_eq_sum_blocks]
    refine Finset.sum_eq_single (i, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, inner_zero_left]
  have h2 : ⟪pureT (vfield i p x), pureT (vfield i p y)⟫ = Tcorr i x y ^ p.1 := by
    rw [inner_pureT, Tcorr_eq_inner_psi, psi_eq_pureT, psi_eq_pureT, inner_pureT]
    exact prod_lvl i p fun l => ∑ c, uvec x l c * uvec y l c
  rw [h1, blockProj_feat_self, blockProj_feat_self, real_inner_smul_left, real_inner_smul_right,
    h2]
  have hn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc Real.sqrt n * aa n i p * Ccut i x * (Real.sqrt n * aa n i p * Ccut i y * Tcorr i x y ^ p.1)
      = Real.sqrt n * Real.sqrt n * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by
        ring
    _ = _ := by rw [hn]

/-- Features with different indices are orthogonal. -/
theorem inner_feat_ne {i i' : Lvl n} {p p' : Deg n} (h : (i', p') ≠ (i, p)) (x y : Point (dn n)) :
    ⟪feat i p x, feat i' p' y⟫ = 0 := by
  rw [inner_eq_sum_blocks]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = (i, p)
  · have hb' : (b.1, b.2) ≠ (i', p') := by
      rw [hb]
      exact fun e => h e.symm
    rw [blockProj_feat_ne hb', inner_zero_right]
  · rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, inner_zero_left]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Rec.Geom ====================

section

/-!
# The projective distance and the correlation `T_i`

Zhou, Suzuki, arXiv:2611.05813, (28), (62) and §5.4.1 (pp. 45, 56):

* `|T_i(x, y)| ≤ 1`;
* `d_i(x, y)² = 2 (1 − |T_i(x, y)|)` when `C_i(x) C_i(y) ≠ 0`;
* `d_i` is symmetric and satisfies the triangle inequality;
* ancestor decay: `|T_{i−1}(x, y)| ≤ |T_i(x, y)|^K`.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

variable {n : ℕ}

/-- The cosine of the angle between the blocks `k` of `x` and `y`. -/
noncomputable def cosk (x y : Point (dn n)) (k : Lvl n) : ℝ :=
  ⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖)

lemma abs_cosk_le_one (x y : Point (dn n)) (k : Lvl n) : |cosk x y k| ≤ 1 := by
  unfold cosk
  have h := abs_real_inner_le_norm (blk x k) (blk y k)
  have hnn : 0 ≤ ‖blk x k‖ * ‖blk y k‖ := by positivity
  rw [abs_div, abs_of_nonneg hnn]
  exact div_le_one_of_le₀ h hnn

lemma Tcorr_eq_prod (i : Lvl n) (x y : Point (dn n)) :
    Tcorr i x y = ∏ k ∈ Finset.univ.filter (fun k : Lvl n => i ≤ k),
      cosk x y k ^ (KK n ^ ((k : ℕ) - i)) := rfl

lemma abs_Tcorr_le_one (i : Lvl n) (x y : Point (dn n)) : |Tcorr i x y| ≤ 1 := by
  rw [Tcorr_eq_prod, Finset.abs_prod]
  refine Finset.prod_le_one (fun k _ => abs_nonneg _) fun k _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_cosk_le_one x y k)

lemma dproj_nonneg (i : Lvl n) (x y : Point (dn n)) : 0 ≤ dproj i x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

lemma dproj_comm (i : Lvl n) (x y : Point (dn n)) : dproj i x y = dproj i y x := by
  unfold dproj
  rw [norm_sub_rev, add_comm]

/-- The triangle inequality for the projective distance. -/
theorem dproj_triangle (i : Lvl n) (x y z : Point (dn n)) :
    dproj i x z ≤ dproj i x y + dproj i y z := by
  unfold dproj
  have h1 : ‖psi i x - psi i z‖ ≤ ‖psi i x - psi i y‖ + ‖psi i y - psi i z‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖psi i x + psi i z‖ ≤ ‖psi i x - psi i y‖ + ‖psi i y + psi i z‖ := by
    have e : psi i x + psi i z = (psi i x - psi i y) + (psi i y + psi i z) := by abel
    rw [e]
    exact norm_add_le _ _
  have h3 : ‖psi i x + psi i z‖ ≤ ‖psi i x + psi i y‖ + ‖psi i y - psi i z‖ := by
    have e : psi i x + psi i z = (psi i x + psi i y) - (psi i y - psi i z) := by abel
    rw [e]
    exact norm_sub_le _ _
  have h4 : ‖psi i x - psi i z‖ ≤ ‖psi i x + psi i y‖ + ‖psi i y + psi i z‖ := by
    have e : psi i x - psi i z = (psi i x + psi i y) - (psi i y + psi i z) := by abel
    rw [e]
    exact norm_sub_le _ _
  rcases min_choice ‖psi i x - psi i y‖ ‖psi i x + psi i y‖ with ha | ha <;>
    rcases min_choice ‖psi i y - psi i z‖ ‖psi i y + psi i z‖ with hb | hb <;>
    rw [ha, hb]
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans h2
  · exact (min_le_right _ _).trans h3
  · exact (min_le_left _ _).trans h4

/-- `d_i² = 2 (1 − |T_i|)` where the directions are defined. -/
theorem sq_dproj {i : Lvl n} {x y : Point (dn n)} (hx : Ccut i x ≠ 0) (hy : Ccut i y ≠ 0) :
    dproj i x y ^ 2 = 2 * (1 - |Tcorr i x y|) := by
  have hnx : ‖psi i x‖ = 1 := norm_psi hx
  have hny : ‖psi i y‖ = 1 := norm_psi hy
  have hT : Tcorr i x y = ⟪psi i x, psi i y⟫ := Tcorr_eq_inner_psi i x y
  have hs : ‖psi i x - psi i y‖ ^ 2 = 2 - 2 * Tcorr i x y := by
    rw [norm_sub_sq_real, hnx, hny, hT]
    ring
  have ha : ‖psi i x + psi i y‖ ^ 2 = 2 + 2 * Tcorr i x y := by
    rw [norm_add_sq_real, hnx, hny, hT]
    ring
  unfold dproj
  rcases le_or_gt 0 (Tcorr i x y) with h | h
  · have hle : ‖psi i x - psi i y‖ ≤ ‖psi i x + psi i y‖ :=
      le_of_sq_le_sq (by rw [hs, ha]; linarith) (norm_nonneg _)
    rw [min_eq_left hle, hs, abs_of_nonneg h]
    ring
  · have hle : ‖psi i x + psi i y‖ ≤ ‖psi i x - psi i y‖ :=
      le_of_sq_le_sq (by rw [hs, ha]; linarith) (norm_nonneg _)
    rw [min_eq_right hle, ha, abs_of_neg h]
    ring

/-- **Ancestor decay**: `|T_j| ≤ |T_i|^K` for `i = j + 1`. -/
theorem abs_Tcorr_pred_le {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ)) (x y : Point (dn n)) :
    |Tcorr j x y| ≤ |Tcorr i x y| ^ KK n := by
  have hset : Finset.univ.filter (fun k : Lvl n => j ≤ k) =
      insert j (Finset.univ.filter (fun k : Lvl n => i ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h1 | h1
      · exact Or.inl h1.symm
      · right
        have h2 : (j : ℕ) < (k : ℕ) := h1
        exact Fin.le_def.2 (by omega)
    · rintro (h | h)
      · rw [h]
      · have h2 : (i : ℕ) ≤ (k : ℕ) := h
        exact Fin.le_def.2 (by omega)
  have hnot : j ∉ Finset.univ.filter (fun k : Lvl n => i ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have h2 : (i : ℕ) ≤ (j : ℕ) := h
    omega
  have hrest : ∏ k ∈ Finset.univ.filter (fun k : Lvl n => i ≤ k),
      cosk x y k ^ (KK n ^ ((k : ℕ) - j)) = Tcorr i x y ^ KK n := by
    rw [Tcorr_eq_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hik : (i : ℕ) ≤ (k : ℕ) := (Finset.mem_filter.1 hk).2
    have e : (k : ℕ) - j = ((k : ℕ) - i) + 1 := by omega
    rw [e, pow_succ, pow_mul]
  rw [Tcorr_eq_prod, hset, Finset.prod_insert hnot, hrest, Nat.sub_self, pow_zero, pow_one,
    abs_mul, abs_pow]
  calc |cosk x y j| * |Tcorr i x y| ^ KK n ≤ 1 * |Tcorr i x y| ^ KK n :=
        mul_le_mul_of_nonneg_right (abs_cosk_le_one x y j) (by positivity)
    _ = |Tcorr i x y| ^ KK n := one_mul _

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Prop42.Grad ====================

section

/-!
# Gradients of `C²` functions

Generic facts used for the Hessian form `⟨v, D(grad W)(x) v⟩`: the gradient represents the
derivative, and the gradient of a `C²` function is differentiable.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Prop42

/-- A smooth map is of class `C²`. -/
lemma contDiff_two_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 f := by
  have h2 := contDiff_infty.1 h 2
  exact_mod_cast h2

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma inner_gradient_eq (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma isBoundedLinearMap_toDual_symm :
    IsBoundedLinearMap ℝ fun L : E →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ E).symm L where
  map_add a b := map_add _ a b
  map_smul c a := by simp
  bound := ⟨1, one_pos, fun a => by simp⟩

lemma differentiable_gradient {W : E → ℝ} (hW : ContDiff ℝ 2 W) :
    Differentiable ℝ (gradient W) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ W) := h1.differentiable (by norm_num)
  have h3 := (isBoundedLinearMap_toDual_symm (E := E)).differentiable.comp h2
  exact h3

end Chain

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Rec.Shift ====================

section

/-!
# Shifted coefficients

Zhou, Suzuki, arXiv:2611.05813, (65) and the proof of Fact 13 (p. 63): with
`Ξ = Ξ~ − (β_j Φ_{j,p}(x0))`, the fields of `Ξ` are the fields of `Ξ~` minus a known mean
function, and

`H^Ξ_{i,p}(y) / (n a²_{i,p}) = H^{Ξ~}_{i,p}(y) / (n a²_{i,p}) − β_i C_i(x0) C_i(y) T_i(x0, y)^p`,

by the covariance kernel of the features. An algorithm querying the field of `Ξ` is simulated
by one querying the field of `Ξ~`, with the same queries and output.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Prop42

variable {n : ℕ}

/-- The mean shift against one feature. -/
lemma inner_shift_feat (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (p : Deg n)
    (y : Point (dn n)) :
    ⟪shift c x0, feat i p y⟫ =
      beta c n i * ((n : ℝ) * aa n i p ^ 2 * Ccut i x0 * Ccut i y * Tcorr i x0 y ^ p.1) := by
  unfold shift
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [sum_inner, Finset.sum_eq_single p]
    · rw [real_inner_smul_left, inner_feat]
    · intro p' _ hp'
      have hne : (i, p) ≠ (i, p') := fun h => hp' (Prod.mk.inj h).2.symm
      rw [real_inner_smul_left, inner_feat_ne hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  · intro j _ hj
    rw [sum_inner]
    refine Finset.sum_eq_zero fun p' _ => ?_
    have hne : (i, p) ≠ (j, p') := fun h => hj (Prod.mk.inj h).1.symm
    rw [real_inner_smul_left, inner_feat_ne hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The energies of the shifted coefficients**, (74). -/
theorem energy_shift (c : Consts) (x0 : Point (dn n)) (Ξt : Coef n) (i : Lvl n) (p : Deg n)
    (y : Point (dn n)) (hna : (n : ℝ) * aa n i p ^ 2 ≠ 0) :
    energy (Ξt - shift c x0) i p y =
      energy Ξt i p y - beta c n i * (Ccut i x0 * Ccut i y * Tcorr i x0 y ^ p.1) := by
  unfold energy fieldp
  rw [inner_sub_left, inner_shift_feat, sub_div]
  congr 1
  have e : beta c n i * ((n : ℝ) * aa n i p ^ 2 * Ccut i x0 * Ccut i y * Tcorr i x0 y ^ p.1) =
      beta c n i * (Ccut i x0 * Ccut i y * Tcorr i x0 y ^ p.1) * ((n : ℝ) * aa n i p ^ 2) := by
    ring
  rw [e]
  exact mul_div_cancel_right₀ _ hna

/-- The mean function of the field of level `i`. -/
noncomputable def meanF (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (y : Point (dn n)) : ℝ :=
  ⟪shift c x0, featLevel i y⟫

lemma contDiff_meanF (c : Consts) (x0 : Point (dn n)) (i : Lvl n) :
    ContDiff ℝ (⊤ : ℕ∞) (meanF c x0 i) :=
  contDiff_const.inner ℝ (contDiff_featLevel i)

lemma field_shift (c : Consts) (x0 : Point (dn n)) (Ξt : Coef n) (i : Lvl n)
    (y : Point (dn n)) :
    field (Ξt - shift c x0) i y = field Ξt i y - meanF c x0 i y := by
  unfold field meanF
  rw [inner_sub_left]

lemma gradient_field_shift (c : Consts) (x0 : Point (dn n)) (Ξt : Coef n) (i : Lvl n)
    (y : Point (dn n)) :
    gradient (field (Ξt - shift c x0) i) y =
      gradient (field Ξt i) y - gradient (meanF c x0 i) y := by
  have hm : DifferentiableAt ℝ (meanF c x0 i) y :=
    (contDiff_meanF c x0 i).differentiable (by simp) y
  have hfun : field (Ξt - shift c x0) i = fun y => field Ξt i y - meanF c x0 i y :=
    funext fun y => field_shift c x0 Ξt i y
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_sub_left, inner_gradient_eq, inner_gradient_eq, inner_gradient_eq, hfun,
    fderiv_fun_sub (differentiable_field Ξt i y) hm]
  rfl

/-- The translation between the field of `Ξ~ − shift` and the field of `Ξ~`. -/
noncomputable def shiftTrans (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (O : Type)
    [MeasurableSpace O] : Trans n O where
  S := fun z => z.2
  T := fun z => (z.2.2.1 - meanF c x0 i z.2.1, z.2.2.2 - gradient (meanF c x0 i) z.2.1)
  S_meas := measurable_snd
  T_meas := by
    have hm : Continuous (meanF c x0 i) := (contDiff_meanF c x0 i).continuous
    have hg : Continuous (gradient (meanF c x0 i)) :=
      (differentiable_gradient (contDiff_two_of_infty (contDiff_meanF c x0 i))).continuous
    exact (measurable_snd.snd.fst.sub (hm.measurable.comp measurable_snd.fst)).prodMk
      (measurable_snd.snd.snd.sub (hg.measurable.comp measurable_snd.fst))

lemma shiftTrans_spec (c : Consts) (x0 : Point (dn n)) (Ξt : Coef n) (i : Lvl n) {O : Type}
    [MeasurableSpace O] (w : O) (y : Point (dn n)) :
    (field (Ξt - shift c x0) i y, gradient (field (Ξt - shift c x0) i) y) =
      (shiftTrans c x0 i O).T (w, y, (field Ξt i ((shiftTrans c x0 i O).S (w, y)),
        gradient (field Ξt i) ((shiftTrans c x0 i O).S (w, y)))) :=
  Prod.ext (field_shift c x0 Ξt i y) (gradient_field_shift c x0 Ξt i y)

/-- An algorithm querying the field of the shifted coefficients, as an algorithm querying the
field of the centred coefficients. -/
theorem shift_output {O : Type} [MeasurableSpace O] {q : ℕ} (c : Consts) (x0 : Point (dn n))
    (i : Lvl n) (A : FieldAlg n O q) (Ξt : Coef n) (w : O) :
    (simAlg A (shiftTrans c x0 i O)).output (field Ξt i) w =
      A.output (field (Ξt - shift c x0) i) w :=
  simAlg_output A _ _ _ w fun y => shiftTrans_spec c x0 Ξt i w y

theorem shift_queries {O : Type} [MeasurableSpace O] {q : ℕ} (c : Consts) (x0 : Point (dn n))
    (i : Lvl n) (A : FieldAlg n O q) (Ξt : Coef n) (w : O) (t : Fin q) :
    (simAlg A (shiftTrans c x0 i O)).queries (field Ξt i) w t =
      A.queries (field (Ξt - shift c x0) i) w t :=
  simAlg_queries A _ _ _ w (fun y => shiftTrans_spec c x0 Ξt i w y) t

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Profile ====================

section

/-!
# The high-degree profile at a distant output (deterministic part of Fact 13)

Zhou, Suzuki, arXiv:2611.05813, Fact 13 (p. 63), (74)–(75). Let `x0 ∈ R`, `Ξ = Ξ~ − shift(x0)`
and let `Z` pass the gate `G^Ξ_i`, so that `C_i(Z) = 1` and
`|H^Ξ_{i,p}(Z)/(n a²) + β_i| < eps_g β_i`. If the energy of the centred coefficients is represented
as `p Σ_t B_t T_t^{p−1}` up to `β_i/20`, then

`|−(p/β_i) Σ_t B_t T_t^{p−1} − 1| ≤ 3/50 + |T_i(x0, Z)|^p`,

since `H^Ξ_{i,p}(Z)/(n a²) = H^{Ξ~}_{i,p}(Z)/(n a²) − β_i T_i(x0, Z)^p`. Moreover
`d_i(Z, x0) ≥ ρ` gives `|T_i(x0, Z)| ≤ 1 − ρ²/2`.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass

variable {n : ℕ}

lemma Tcorr_comm (i : Lvl n) (x y : Point (dn n)) : Tcorr i x y = Tcorr i y x := by
  rw [Tcorr_eq_inner_psi, Tcorr_eq_inner_psi, real_inner_comm]

/-- `d_i ≥ ρ` bounds the correlation away from `±1`. -/
lemma abs_Tcorr_le_of_dproj {i : Lvl n} {x y : Point (dn n)} (hx : Ccut i x ≠ 0)
    (hy : Ccut i y ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (h : ρ ≤ dproj i x y) :
    |Tcorr i x y| ≤ 1 - ρ ^ 2 / 2 := by
  have h1 := sq_dproj hx hy
  have h2 : ρ ^ 2 ≤ dproj i x y ^ 2 := pow_le_pow_left₀ hρ0 h 2
  linarith

/-- **The profile at a distant output.** -/
theorem profile_core (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {x0 Z : Point (dn n)} (hx0 : x0 ∈ shell n) {Ξt : Coef n}
    (hgate : Ccut i Z = 1 ∧ ∀ p : Deg n,
      |energy (Ξt - shift c x0) i p Z + beta c n i| < epsG * beta c n i)
    {q : ℕ} (B T : Fin q → ℝ) (p : Deg n)
    (hB : |energy Ξt i p Z - (p.1 : ℝ) * ∑ t, B t * T t ^ (p.1 - 1)| ≤ beta c n i / 20) :
    |-((p.1 : ℝ) / beta c n i) * ∑ t, B t * T t ^ (p.1 - 1) - 1| ≤
      3 / 50 + |Tcorr i x0 Z| ^ p.1 := by
  have hna : (n : ℝ) * aa n i p ^ 2 ≠ 0 := by
    have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := aa_pos₀ n i p
    positivity
  have hes := energy_shift c x0 Ξt i p Z hna
  rw [Ccut_eq_one_of_shell hn hx0 i, hgate.1, one_mul, one_mul] at hes
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (p.1 : ℝ) * ∑ t, B t * T t ^ (p.1 - 1) := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = Tcorr i x0 Z ^ p.1 := ⟨_, rfl⟩
  rw [← hS] at hB
  rw [← hT0] at hes
  have hg := abs_lt.1 (hgate.2 p)
  rw [hes] at hg
  have hb := abs_le.1 hB
  have hT0a : |T0| = |Tcorr i x0 Z| ^ p.1 := by rw [hT0, abs_pow]
  have hT1 : beta c n i * T0 ≤ beta c n i * |T0| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
  have hT2 : -(beta c n i * |T0|) ≤ beta c n i * T0 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le T0) hβ.le
    linarith
  have key : -((p.1 : ℝ) / beta c n i) * ∑ t, B t * T t ^ (p.1 - 1) - 1 =
      (-S - beta c n i) / beta c n i := by
    rw [hS]
    field_simp
  have heps : epsG = 1 / 100 := rfl
  rw [heps] at hg
  rw [key, abs_div, abs_of_pos hβ, div_le_iff₀ hβ, ← hT0a, abs_le]
  constructor
  · nlinarith [hg.1, hg.2, hb.1, hb.2]
  · nlinarith [hg.1, hg.2, hb.1, hb.2]

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.TwoRates ====================

section

/-!
# Two rates from the high-degree profile (the analytic core of Fact 14)

Zhou, Suzuki, arXiv:2611.05813, Fact 14 (p. 64), (77), following the two-window argument of
Lemma 5.4. Let `|T_t| ≤ 1` and suppose that for `p = Q^16 ℓ`, `ℓ = 4, 6, …, Q^48`,

`|−(p/β) Σ_t B_t T_t^{p−1} − 1| ≤ 1/10`.

With `s_t = −log |T_t|` this is `|ℓ g(ℓ) − 1| ≤ 1/10` for the exponential sum
`g(ℓ) = Σ_t c_t e^{−σ_t ℓ}`, `σ_t = Q^16 s_t`. Lemma 5.3 at the scales `u_0 = 102400 Q` and
`u_1 = 2^{-20} Q^46` gives two nonzero terms with

`Q^{-48} < σ_1 < 10240 · 2^20 Q^{-45}`, `2^{-20}/(102400 Q³) < σ_2 < 1/10`.

In terms of `D_t = 2 (1 − |T_t|)`, which is `d_i(y_t, Z)²`: `s ≤ 2 (1 − e^{-s}) ≤ 2 s` for
`0 ≤ s ≤ 1`, hence `D_2 < 1/(5 Q^16)`, `4 D_1 ≤ D_2` and `D_2 > 4 Q^{-64}`.
-/

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC

/-- `s ≤ 2 (1 − e^{-s}) ≤ 2 s` for `0 ≤ s ≤ 1`. -/
lemma one_sub_exp_bounds {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s ≤ 2 * (1 - Real.exp (-s)) ∧ 2 * (1 - Real.exp (-s)) ≤ 2 * s := by
  have hup : 1 - s ≤ Real.exp (-s) := by
    have := Real.add_one_le_exp (-s)
    linarith
  have hlo : Real.exp (-s) ≤ 1 - s / 2 := by
    have h2 : Real.exp s ≥ 1 + s := by
      have := Real.add_one_le_exp s
      linarith
    have h3 : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
    have h4 : (Real.exp s)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ (by linarith) h2
    have h5 : (1 + s)⁻¹ ≤ 1 - s / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [h3]
    exact h4.trans h5
  constructor <;> linarith

/-- **Two rates.** -/
theorem two_rates (Qn : ℕ) (hQ : 4 ≤ Qn) (hQe : Even Qn) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Qn)
    (B T : Fin q → ℝ) {β : ℝ} (hβ : 0 < β) (hT : ∀ t, |T t| ≤ 1)
    (hprof : ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ Qn ^ 48 → Even ℓ →
      |-(((Qn ^ 16 * ℓ : ℕ) : ℝ) / β) * ∑ t, B t * T t ^ (Qn ^ 16 * ℓ - 1) - 1| ≤ 1 / 10) :
    ∃ j1 j2 : Fin q, T j1 ≠ 0 ∧ T j2 ≠ 0 ∧
      2 * (1 - |T j2|) < 1 / (5 * (Qn : ℝ) ^ 16) ∧
      4 * (2 * (1 - |T j1|)) ≤ 2 * (1 - |T j2|) ∧
      4 * ((Qn : ℝ) ^ 64)⁻¹ < 2 * (1 - |T j2|) := by
  classical
  have hQr : (4 : ℝ) ≤ Qn := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Qn := by linarith
  -- the exponential sum
  obtain ⟨cs, hcs⟩ : ∃ cs : Fin q → ℝ, cs = fun t =>
      if T t = 0 then 0 else -((Qn : ℝ) ^ 16) * B t / (β * T t) := ⟨_, rfl⟩
  obtain ⟨ss, hss⟩ : ∃ ss : Fin q → ℝ, ss = fun t =>
      if T t = 0 then 0 else -((Qn : ℝ) ^ 16) * Real.log |T t| := ⟨_, rfl⟩
  have hss0 : ∀ t, 0 ≤ ss t := by
    intro t
    rw [hss]
    by_cases h : T t = 0
    · simp only [if_pos h]
      exact le_rfl
    · simp only [if_neg h]
      have hl : Real.log |T t| ≤ 0 := Real.log_nonpos (abs_nonneg _) (hT t)
      have : 0 ≤ (Qn : ℝ) ^ 16 := by positivity
      nlinarith
  have hterm : ∀ (ℓ : ℕ), 1 ≤ ℓ → Even ℓ → ∀ t : Fin q,
      cs t * Real.exp (-(ss t * ℓ)) =
        -((Qn : ℝ) ^ 16 / β) * (B t * T t ^ (Qn ^ 16 * ℓ - 1)) := by
    intro ℓ hℓ hℓe t
    have hp2 : 2 ≤ Qn ^ 16 * ℓ := by
      have h16 : 2 ≤ Qn ^ 16 := by
        calc 2 ≤ 4 ^ 16 := by norm_num
          _ ≤ Qn ^ 16 := Nat.pow_le_pow_left hQ 16
      exact h16.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpe : Even (Qn ^ 16 * ℓ) := hℓe.mul_left _
    obtain ⟨Pp, hPp⟩ : ∃ Pp : ℕ, Pp = Qn ^ 16 * ℓ := ⟨_, rfl⟩
    rw [← hPp] at hp2 hpe ⊢
    rw [hcs, hss]
    by_cases h : T t = 0
    · simp only [if_pos h]
      rw [h, zero_pow (by omega), mul_zero, mul_zero, zero_mul]
    · simp only [if_neg h]
      have habs : 0 < |T t| := abs_pos.2 h
      have hexp : Real.exp (-(-((Qn : ℝ) ^ 16) * Real.log |T t| * ℓ)) = |T t| ^ Pp := by
        have e : -(-((Qn : ℝ) ^ 16) * Real.log |T t| * ℓ) = (Pp : ℝ) * Real.log |T t| := by
          rw [hPp]
          push_cast
          ring
        rw [e, Real.exp_nat_mul, Real.exp_log habs]
      have hpow : |T t| ^ Pp = T t * T t ^ (Pp - 1) := by
        rw [hpe.pow_abs, ← pow_succ']
        congr 1
        omega
      rw [hexp, hpow]
      field_simp
  have hf : ∀ p : ℕ, 4 ≤ p → p ≤ Qn ^ 48 → Even p →
      |(p : ℝ) * ∑ j, cs j * Real.exp (-(ss j * p)) - 1| ≤ 1 / 10 := by
    intro ℓ h4 hle hev
    have h := hprof ℓ h4 hle hev
    have e : (ℓ : ℝ) * ∑ j, cs j * Real.exp (-(ss j * ℓ)) =
        -(((Qn ^ 16 * ℓ : ℕ) : ℝ) / β) * ∑ t, B t * T t ^ (Qn ^ 16 * ℓ - 1) := by
      rw [Finset.sum_congr rfl fun t _ => hterm ℓ (by omega) hev t, ← Finset.mul_sum]
      push_cast
      ring
    rw [e]
    exact h
  -- Lemma 5.3 at two scales
  have hP8 : 8 ≤ Qn ^ 48 := by
    calc 8 ≤ 4 ^ 48 := by norm_num
      _ ≤ Qn ^ 48 := Nat.pow_le_pow_left hQ 48
  have hPe : Even (Qn ^ 48) := hQe.pow_of_ne_zero (by norm_num)
  have hPcast : ((Qn ^ 48 : ℕ) : ℝ) = (Qn : ℝ) ^ 48 := by push_cast; rfl
  have h45 : (4 : ℝ) ^ 45 ≤ (Qn : ℝ) ^ 45 := pow_le_pow_left₀ (by norm_num) hQr 45
  have hupper : (2 : ℝ)⁻¹ ^ 20 * ((Qn ^ 48 : ℕ) : ℝ) / (Qn : ℝ) ^ 2 = (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 46 := by
    rw [hPcast]
    field_simp
  have hscale : 102400 * (Qn : ℝ) ≤ (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 46 := by
    have e : (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 46 = (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 45 * Qn := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hQ0.le
    have : (102400 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 20 * 4 ^ 45 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h45 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 20)]
  obtain ⟨j2, hc2, hlo2, hhi2⟩ := SampQueryLB.WarmSLC.lemma_5_3 (Qn ^ 48) Qn q hP8 hPe hq hqQ
    cs ss hss0 hf (102400 * (Qn : ℝ)) (by nlinarith) (by rw [hupper]; exact hscale)
  obtain ⟨j1, hc1, hlo1, hhi1⟩ := SampQueryLB.WarmSLC.lemma_5_3 (Qn ^ 48) Qn q hP8 hPe hq hqQ
    cs ss hss0 hf ((2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 46) (by nlinarith) (by rw [hupper])
  -- the terms are nonzero
  have hT1 : T j1 ≠ 0 := by
    intro h
    apply hc1
    rw [hcs]
    simp only [if_pos h]
  have hT2 : T j2 ≠ 0 := by
    intro h
    apply hc2
    rw [hcs]
    simp only [if_pos h]
  refine ⟨j1, j2, hT1, hT2, ?_⟩
  -- the rates `s_j = −log |T_j|`
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = -Real.log |T j1| := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = -Real.log |T j2| := ⟨_, rfl⟩
  have hss1 : ss j1 = (Qn : ℝ) ^ 16 * s1 := by
    rw [hss, hs1]
    simp only [if_neg hT1]
    ring
  have hss2 : ss j2 = (Qn : ℝ) ^ 16 * s2 := by
    rw [hss, hs2]
    simp only [if_neg hT2]
    ring
  have hp16 : (0 : ℝ) < (Qn : ℝ) ^ 16 := by positivity
  have hs1n : 0 ≤ s1 := by
    have := hss0 j1
    rw [hss1] at this
    exact nonneg_of_mul_nonneg_right this hp16
  have hs2n : 0 ≤ s2 := by
    have := hss0 j2
    rw [hss2] at this
    exact nonneg_of_mul_nonneg_right this hp16
  have he1 : |T j1| = Real.exp (-s1) := by
    rw [hs1, neg_neg, Real.exp_log (abs_pos.2 hT1)]
  have he2 : |T j2| = Real.exp (-s2) := by
    rw [hs2, neg_neg, Real.exp_log (abs_pos.2 hT2)]
  -- the windows
  rw [hss2] at hlo2 hhi2
  rw [hss1] at hlo1 hhi1
  have hhi2' : s2 < 1 / (10 * (Qn : ℝ) ^ 16) := by
    have e : 10240 * (Qn : ℝ) / (102400 * (Qn : ℝ)) = 1 / 10 := by
      field_simp
      norm_num
    rw [e] at hhi2
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hlo2' : (2 : ℝ)⁻¹ ^ 20 / (102400 * (Qn : ℝ) ^ 19) < s2 := by
    have e : (2 : ℝ)⁻¹ ^ 20 / ((Qn : ℝ) ^ 2 * (102400 * (Qn : ℝ))) =
        (Qn : ℝ) ^ 16 * ((2 : ℝ)⁻¹ ^ 20 / (102400 * (Qn : ℝ) ^ 19)) := by
      field_simp
    rw [e] at hlo2
    exact lt_of_mul_lt_mul_left hlo2 hp16.le
  have hhi1' : s1 < 10240 * 2 ^ 20 / (Qn : ℝ) ^ 61 := by
    have e : 10240 * (Qn : ℝ) / ((2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 46) =
        (Qn : ℝ) ^ 16 * (10240 * 2 ^ 20 / (Qn : ℝ) ^ 61) := by
      field_simp
    rw [e] at hhi1
    exact lt_of_mul_lt_mul_left hhi1 hp16.le
  have hs2le : s2 ≤ 1 := by
    have h1 : 1 / (10 * (Qn : ℝ) ^ 16) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (Qn : ℝ) ^ 16 := one_le_pow₀ (by linarith)
      linarith
    linarith
  have h42 : (4 : ℝ) ^ 42 ≤ (Qn : ℝ) ^ 42 := pow_le_pow_left₀ (by norm_num) hQr 42
  have hp19 : (0 : ℝ) < (Qn : ℝ) ^ 19 := by positivity
  have hp61 : (0 : ℝ) < (Qn : ℝ) ^ 61 := by positivity
  have hp64 : (0 : ℝ) < (Qn : ℝ) ^ 64 := by positivity
  -- `8 s1 ≤ s2`
  have h8 : 8 * s1 ≤ s2 := by
    have ha : 8 * (10240 * 2 ^ 20 / (Qn : ℝ) ^ 61) ≤ (2 : ℝ)⁻¹ ^ 20 / (102400 * (Qn : ℝ) ^ 19) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hp61 (by positivity)]
      have e : (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 61 = (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 42 * (Qn : ℝ) ^ 19 := by
        ring
      rw [e]
      have hnum : 8 * (10240 * 2 ^ 20) * (102400 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 20 * 4 ^ 42 := by norm_num
      have hmono : (2 : ℝ)⁻¹ ^ 20 * 4 ^ 42 ≤ (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 42 :=
        mul_le_mul_of_nonneg_left h42 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (hnum.trans hmono) hp19.le]
    linarith
  have hs1le : s1 ≤ 1 := by linarith
  obtain ⟨hb1lo, hb1hi⟩ := one_sub_exp_bounds hs1n hs1le
  obtain ⟨hb2lo, hb2hi⟩ := one_sub_exp_bounds hs2n hs2le
  rw [he1, he2]
  refine ⟨?_, ?_, ?_⟩
  · have e : 1 / (5 * (Qn : ℝ) ^ 16) = 2 * (1 / (10 * (Qn : ℝ) ^ 16)) := by
      field_simp
      norm_num
    rw [e]
    linarith
  · linarith
  · have ha : 4 * ((Qn : ℝ) ^ 64)⁻¹ ≤ (2 : ℝ)⁻¹ ^ 20 / (102400 * (Qn : ℝ) ^ 19) := by
      rw [inv_eq_one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ hp64 (by positivity)]
      have e : (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 64 = (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 45 * (Qn : ℝ) ^ 19 := by
        ring
      rw [e]
      have hnum : 4 * (102400 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 20 * 4 ^ 45 := by norm_num
      have hmono : (2 : ℝ)⁻¹ ^ 20 * 4 ^ 45 ≤ (2 : ℝ)⁻¹ ^ 20 * (Qn : ℝ) ^ 45 :=
        mul_le_mul_of_nonneg_left h45 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (hnum.trans hmono) hp19.le]
    linarith

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.TwoQueries ====================

section

/-!
# Two nearby separated queries (the geometric part of Fact 14)

Zhou, Suzuki, arXiv:2611.05813, Fact 14 (p. 64), (76). Let `T_t = T_i(Z, y_t)` when
`C_i(Z) C_i(y_t) > 0` and `0` otherwise (`Tnode`), and `D_t = 2 (1 − |T_t|)`. If two indices
have `T ≠ 0`, `D_2 < 1/(5 Q^16)`, `4 D_1 ≤ D_2` and `D_2 > 4 Q^{-64}`, then both queries have
positive cutoffs, lie within `(5 Q^16)^{-1/2}` of `Z` in the projective distance `d_i`, and

`d_i(y_1, y_2) ≥ d_i(y_2, Z) − d_i(y_1, Z) ≥ d_i(y_2, Z)/2 > Q^{-32}`.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

variable {n : ℕ}

lemma abs_Tnode_le_one (i : Lvl n) (X y : Point (dn n)) : |Tnode i X y| ≤ 1 := by
  unfold Tnode
  by_cases h : 0 < Ccut i X * Ccut i y
  · rw [if_pos h]
    exact abs_Tcorr_le_one i X y
  · rw [if_neg h, abs_zero]
    exact zero_le_one

/-- A nonzero node has positive cutoffs, and its value is the correlation. -/
lemma Tnode_ne_zero {i : Lvl n} {X y : Point (dn n)} (h : Tnode i X y ≠ 0) :
    0 < Ccut i X * Ccut i y ∧ Tnode i X y = Tcorr i X y := by
  unfold Tnode at h ⊢
  by_cases hc : 0 < Ccut i X * Ccut i y
  · rw [if_pos hc]
    exact ⟨hc, rfl⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The squared distance to the output, from a nonzero node. -/
lemma sq_dproj_of_Tnode {i : Lvl n} {X y : Point (dn n)} (h : Tnode i X y ≠ 0) :
    dproj i X y ^ 2 = 2 * (1 - |Tnode i X y|) := by
  obtain ⟨hc, he⟩ := Tnode_ne_zero h
  have hX : Ccut i X ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hc
    exact lt_irrefl _ hc
  have hy : Ccut i y ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hc
    exact lt_irrefl _ hc
  rw [he]
  exact sq_dproj hX hy

/-- **Two nearby separated queries.** -/
theorem two_queries_geom {i : Lvl n} {Z y1 y2 : Point (dn n)} {Qr : ℝ} (hQ : 1 ≤ Qr)
    (h1 : Tnode i Z y1 ≠ 0) (h2 : Tnode i Z y2 ≠ 0)
    (hD2 : 2 * (1 - |Tnode i Z y2|) < 1 / (5 * Qr ^ 16))
    (hD12 : 4 * (2 * (1 - |Tnode i Z y1|)) ≤ 2 * (1 - |Tnode i Z y2|))
    (hD2lo : 4 * (Qr ^ 64)⁻¹ < 2 * (1 - |Tnode i Z y2|)) :
    0 < Ccut i Z * Ccut i y1 ∧ 0 < Ccut i Z * Ccut i y2 ∧
      dproj i Z y1 ^ 2 < 1 / (5 * Qr ^ 16) ∧ dproj i Z y2 ^ 2 < 1 / (5 * Qr ^ 16) ∧
      (Qr ^ 32)⁻¹ < dproj i y1 y2 := by
  have hs1 := sq_dproj_of_Tnode h1
  have hs2 := sq_dproj_of_Tnode h2
  rw [← hs1, ← hs2] at hD12
  rw [← hs2] at hD2 hD2lo
  have hd1 := dproj_nonneg i Z y1
  have hd2 := dproj_nonneg i Z y2
  -- `2 d(Z, y1) ≤ d(Z, y2)`
  have hhalf : 2 * dproj i Z y1 ≤ dproj i Z y2 := by
    refine le_of_sq_le_sq ?_ hd2
    nlinarith
  -- `d(Z, y2) > 2 Q^{-32}`
  have hQ32 : (0 : ℝ) < Qr ^ 32 := by positivity
  have hlo : 2 * (Qr ^ 32)⁻¹ < dproj i Z y2 := by
    refine lt_of_pow_lt_pow_left₀ 2 hd2 ?_
    have e : (2 * (Qr ^ 32)⁻¹) ^ 2 = 4 * (Qr ^ 64)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul]
      norm_num
    rw [e]
    exact hD2lo
  have htri : dproj i Z y2 ≤ dproj i Z y1 + dproj i y1 y2 := dproj_triangle i Z y1 y2
  refine ⟨(Tnode_ne_zero h1).1, (Tnode_ne_zero h2).1, ?_, hD2, ?_⟩
  · have : dproj i Z y1 ^ 2 ≤ dproj i Z y2 ^ 2 := by nlinarith
    linarith
  · linarith

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.FieldFact ====================

section

/-!
# Fact 14 for an algorithm querying one field

Zhou, Suzuki, arXiv:2611.05813, Facts 13 and 14 (pp. 63–64), for an algorithm that queries the
field of level `i` of the shifted coefficients `Ξ = Ξ~ − shift(x0)` directly.

Suppose the conclusion of Theorem 6 holds for the simulating algorithm on the centred field with
error `β_i / 20` outside an event of probability `ζ`. Then, outside that event, an output `Z`
with `G^Ξ_i(Z) > 0` and `d_i(Z, x0) ≥ ρ_*` has two queries `y, y'` with positive cutoffs,

`d_i(Z, y)², d_i(Z, y')² < 1/(5 Q^16)` and `d_i(y, y') > Q^{-32} = P^{-1/2}`.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass

variable {n : ℕ}

/-- Two queries with positive cutoffs, close to `Z` and separated from each other. -/
def GoodPair (i : Lvl n) (Z : Point (dn n)) {q : ℕ} (y : Fin q → Point (dn n)) : Prop :=
  ∃ j1 j2 : Fin q, 0 < Ccut i Z * Ccut i (y j1) ∧ 0 < Ccut i Z * Ccut i (y j2) ∧
    dproj i Z (y j1) ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16) ∧
    dproj i Z (y j2) ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16) ∧
    ((QQ n : ℝ) ^ 32)⁻¹ < dproj i (y j1) (y j2)

/-- The degree `Q^16 ℓ` for an even `ℓ` with `4 ≤ ℓ ≤ Q^48`. -/
lemma step_mem_degs {ℓ : ℕ} (h4 : 4 ≤ ℓ) (hle : ℓ ≤ QQ n ^ 48) (hev : Even ℓ) :
    QQ n ^ 16 * ℓ ∈ degs n := by
  have hQ1 : 1 ≤ QQ n ^ 16 := Nat.one_le_pow _ _ (QQ_pos n)
  unfold degs PP
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_, hev.mul_left _⟩
  · have h : QQ n ^ 16 * ℓ ≤ QQ n ^ 16 * QQ n ^ 48 := Nat.mul_le_mul_left _ hle
    have e : QQ n ^ 16 * QQ n ^ 48 = QQ n ^ 64 := by ring
    omega
  · calc 4 ≤ ℓ := h4
      _ = 1 * ℓ := (one_mul ℓ).symm
      _ ≤ QQ n ^ 16 * ℓ := Nat.mul_le_mul_right ℓ hQ1

/-- The tail of the mean shift at a distant output: `|T|^p ≤ 1/25`. -/
lemma tail_le {T0 : ℝ} (hT0 : |T0| ≤ 1 - rhoStar n ^ 2 / 2) (hQ : 4 ≤ QQ n) {ℓ : ℕ}
    (h4 : 4 ≤ ℓ) : |T0| ^ (QQ n ^ 16 * ℓ) ≤ 1 / 25 := by
  have hQr : (4 : ℝ) ≤ QQ n := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < QQ n := by linarith
  have hρ : rhoStar n ^ 2 = ((QQ n : ℝ) ^ 8)⁻¹ := by
    unfold rhoStar
    rw [inv_pow, ← pow_mul]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = rhoStar n ^ 2 / 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx, hρ]
    positivity
  rw [← hx] at hT0
  have h1 : |T0| ≤ Real.exp (-x) := hT0.trans (Real.one_sub_le_exp_neg x)
  have h2 : |T0| ^ (QQ n ^ 16 * ℓ) ≤ Real.exp (-x) ^ (QQ n ^ 16 * ℓ) :=
    pow_le_pow_left₀ (abs_nonneg _) h1 _
  have h3 : Real.exp (-x) ^ (QQ n ^ 16 * ℓ) = Real.exp (-(((QQ n ^ 16 * ℓ : ℕ) : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h4' : (4 : ℝ) ≤ ((QQ n ^ 16 * ℓ : ℕ) : ℝ) * x := by
    rw [hx, hρ]
    push_cast
    have hl : (4 : ℝ) ≤ ℓ := by exact_mod_cast h4
    have h8 : (2 : ℝ) ≤ (QQ n : ℝ) ^ 8 := by
      calc (2 : ℝ) ≤ 4 ^ 8 := by norm_num
        _ ≤ (QQ n : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hQr 8
    have e : (QQ n : ℝ) ^ 16 * (ℓ : ℝ) * (((QQ n : ℝ) ^ 8)⁻¹ / 2) = (QQ n : ℝ) ^ 8 * ℓ / 2 := by
      field_simp
    rw [e]
    have h9 : (8 : ℝ) ≤ (QQ n : ℝ) ^ 8 * ℓ := by
      nlinarith [mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 hl)]
    linarith
  have h5 : Real.exp (-(((QQ n ^ 16 * ℓ : ℕ) : ℝ) * x)) ≤ Real.exp (-4) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (-4) ≤ 1 / 25 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h4e : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h25 : (25 : ℝ) ≤ Real.exp 4 := by
      rw [h4e]
      calc (25 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h25
  rw [h3] at h2
  exact h2.trans (h5.trans h6)

/-- **Fact 14 for one field, pointwise.** -/
theorem fieldFact_point (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) (hQ : 4 ≤ QQ n) {q : ℕ} (hq1 : 1 ≤ q)
    (hqQ : q ≤ QQ n) {Ξt : Coef n} {Z : Point (dn n)} (y : Fin q → Point (dn n))
    (hgate : Ccut i Z = 1 ∧ ∀ p : Deg n,
      |energy (Ξt - shift c x0) i p Z + beta c n i| < epsG * beta c n i)
    (hfar : rhoStar n ≤ dproj i Z x0) (B : Fin q → ℝ)
    (h6 : ∀ p : Deg n, |energy Ξt i p Z - (p.1 : ℝ) * ∑ t, B t * Tnode i Z (y t) ^ (p.1 - 1)| ≤
      beta c n i / 20) :
    GoodPair i Z y := by
  have hQr : (4 : ℝ) ≤ QQ n := by exact_mod_cast hQ
  have hρ0 : 0 ≤ rhoStar n := by
    unfold rhoStar
    positivity
  have hZ : Ccut i Z ≠ 0 := by
    rw [hgate.1]
    exact one_ne_zero
  have hx0c : Ccut i x0 ≠ 0 := by
    rw [Ccut_eq_one_of_shell hn hx0 i]
    exact one_ne_zero
  have hT0 : |Tcorr i x0 Z| ≤ 1 - rhoStar n ^ 2 / 2 := by
    rw [Tcorr_comm]
    exact abs_Tcorr_le_of_dproj hZ hx0c hρ0 hfar
  have hQe : Even (QQ n) := by
    unfold QQ
    exact (even_two).pow_of_ne_zero (Nat.succ_ne_zero _)
  have hprof : ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ QQ n ^ 48 → Even ℓ →
      |-(((QQ n ^ 16 * ℓ : ℕ) : ℝ) / beta c n i) *
        ∑ t, B t * Tnode i Z (y t) ^ (QQ n ^ 16 * ℓ - 1) - 1| ≤ 1 / 10 := by
    intro ℓ h4 hle hev
    have hp := profile_core c hn hβ hx0 hgate B (fun t => Tnode i Z (y t))
      ⟨QQ n ^ 16 * ℓ, step_mem_degs h4 hle hev⟩ (h6 _)
    have ht := tail_le hT0 hQ h4
    have hp' : |-(((QQ n ^ 16 * ℓ : ℕ) : ℝ) / beta c n i) *
        ∑ t, B t * Tnode i Z (y t) ^ (QQ n ^ 16 * ℓ - 1) - 1| ≤
        3 / 50 + |Tcorr i x0 Z| ^ (QQ n ^ 16 * ℓ) := hp
    linarith
  obtain ⟨j1, j2, h1, h2, hD2, hD12, hD2lo⟩ := two_rates (QQ n) hQ hQe hq1 hqQ B
    (fun t => Tnode i Z (y t)) hβ (fun t => abs_Tnode_le_one i Z (y t)) hprof
  obtain ⟨hc1, hc2, hd1, hd2, hsep⟩ :=
    two_queries_geom (Qr := (QQ n : ℝ)) (by linarith) h1 h2 hD2 hD12 hD2lo
  exact ⟨j1, j2, hc1, hc2, hd1, hd2, hsep⟩

/-- **Fact 14 for one field.** If the representation of Theorem 6 holds for the simulating
algorithm on the centred field with error at most `β_i / 20` outside an event of probability
`ζ`, then outside that event a distant output passing the gate has two separated queries. -/
theorem fieldFact_prob (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) (hQ : 4 ≤ QQ n) {q : ℕ} (hq1 : 1 ≤ q)
    (hqQ : q ≤ QQ n)
    (h45 : ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ i x →
      Ccut i x = 1 ∧ ∀ p : Deg n, |energy Ξ i p x + beta c n i| < epsG * beta c n i)
    {O : Type} [MeasurableSpace O] (μO : Measure O) (A : FieldAlg n O q) {ζ err : ℝ}
    (herr : err ≤ beta c n i / 20) (B : Fin q → O × Replies n q → ℝ)
    (h6 : ((mu n).prod μO) {z | ¬ ∀ p : Deg n,
      |energy z.1 i p ((simAlg A (shiftTrans c x0 i O)).output (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q,
          B t (z.2, (simAlg A (shiftTrans c x0 i O)).replies (field z.1 i) z.2) *
            Tnode i ((simAlg A (shiftTrans c x0 i O)).output (field z.1 i) z.2)
              ((simAlg A (shiftTrans c x0 i O)).queries (field z.1 i) z.2 t) ^ (p.1 - 1)| ≤ err} ≤
        ENNReal.ofReal ζ) :
    ((mu n).prod μO) {z |
        0 < gate c (z.1 - shift c x0) i (A.output (field (z.1 - shift c x0) i) z.2) ∧
        rhoStar n ≤ dproj i (A.output (field (z.1 - shift c x0) i) z.2) x0 ∧
        ¬ GoodPair i (A.output (field (z.1 - shift c x0) i) z.2)
          (A.queries (field (z.1 - shift c x0) i) z.2)} ≤ ENNReal.ofReal ζ := by
  refine (measure_mono ?_).trans h6
  rintro ⟨Ξt, w⟩ ⟨hg, hfar, hno⟩
  show ¬ ∀ p : Deg n, _
  intro hall
  apply hno
  have hout := shift_output c x0 i A Ξt w
  have hqs : ∀ t, (simAlg A (shiftTrans c x0 i O)).queries (field Ξt i) w t =
      A.queries (field (Ξt - shift c x0) i) w t := fun t => shift_queries c x0 i A Ξt w t
  refine fieldFact_point c hn hβ hx0 hQ hq1 hqQ (A.queries (field (Ξt - shift c x0) i) w)
    (h45 _ _ hg) hfar
    (fun t => B t (w, (simAlg A (shiftTrans c x0 i O)).replies (field Ξt i) w)) fun p => ?_
  have h := hall p
  simp only [hout, hqs] at h
  exact h.trans herr

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Gate.Smooth ====================

section

/-!
# Smoothness of the gates and of the prefix potentials (Lemma 4.1)

Zhou, Suzuki, arXiv:2611.05813, §4.1, Lemma 4.1 (p. 25): the gates `G_i`, the gate products `A_i`
and the potentials `V_i` are smooth. Here they are shown to be smooth jointly in the coefficient
vector and the point, which gives at once the smoothness in the point for fixed coefficients and
the Borel measurability of the gradient as a function of both.

The radial factors `J(‖x_j‖/√n)` are smooth because `J` vanishes near `0`; the logarithm in the
gate is applied to a sum of hyperbolic cosines, which is positive.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Radial functions of one block -/

/-- A function vanishing on `(-∞, r₀]`, `r₀ > 0`, composed with `x ↦ ‖x_l‖/√n` vanishes near a
point whose block `l` is zero. -/
lemma eventually_radial_eq_zero {f : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, f (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact h0 0 hr0.le
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (r0 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine h0 _ ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => f (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_radial_eq_zero hr0 h0 h)
  · exact hf.contDiffAt.comp x ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-! ## Fields and energies, jointly in `(Ξ, x)` -/

lemma contDiff_fieldp_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2) =
      fun z => ⟪z.1, feat j p z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_feat j p).comp contDiff_snd)

lemma contDiff_field_joint (j : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => field z.1 j z.2 := by
  have h : (fun z : Coef n × Point (dn n) => field z.1 j z.2) =
      fun z => ⟪z.1, featLevel j z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_featLevel j).comp contDiff_snd)

lemma contDiff_energy_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => energy z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => energy z.1 j p z.2) =
      fun z => fieldp z.1 j p z.2 / ((n : ℝ) * aa n j p ^ 2) := rfl
  rw [h]
  exact (contDiff_fieldp_joint j p).div_const _

/-! ## The gate -/

/-- The sum inside the logarithm of the gate (19). -/
noncomputable def coshSum (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : ℝ :=
  ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) * (energy Ξ i p x + beta c n i))

lemma coshSum_pos (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 < coshSum c Ξ i x := by
  have hne : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩
  exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty

lemma gate_eq (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i x =
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c Ξ i x)) := rfl

lemma gate_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gate c Ξ i x := by
  rw [gate_eq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Jcut_nonneg _) (gCut_nonneg _)

lemma gateProd_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gateProd c Ξ i x :=
  Finset.prod_nonneg fun _ _ => gate_nonneg c Ξ _ x

lemma contDiff_coshSum_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2) = fun z =>
      ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) *
        (energy z.1 i p z.2 + beta c n i)) := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_const.mul
    ((contDiff_const.mul ((contDiff_energy_joint i p).add contDiff_const)).cosh)

/-- The gate is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gate_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gate c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gate c z.1 i z.2) = fun z =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk z.2 j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c z.1 i z.2)) := rfl
  rw [h]
  have hJ : ∀ j : Lvl n, ContDiff ℝ ∞ fun z : Coef n × Point (dn n) =>
      Jcut (‖blk z.2 j‖ / Real.sqrt n) := fun j =>
    (contDiff_radial contDiff_Jcut (r0 := 0.725) (by norm_num)
      (fun r hr => Jcut_of_le hr) j).comp contDiff_snd
  have hlog : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Real.log (coshSum c z.1 i z.2) :=
    (contDiff_coshSum_joint c i).log fun z => (coshSum_pos c z.1 i z.2).ne'
  exact (contDiff_prod fun j _ => hJ j).mul (contDiff_gCut.comp (contDiff_const.mul hlog))

/-- The gate product is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gateProd_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2) = fun z =>
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => j < i), gate c z.1 j z.2 := rfl
  rw [h]
  exact contDiff_prod fun j _ => contDiff_gate_joint c j

/-- The prefix potentials are smooth, jointly in the coefficients and the point. -/
theorem contDiff_Vpre_joint (c : Consts) (k : ℕ) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2 := by
  have h : (fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2) = fun z =>
      3 / 4 * ‖z.2‖ ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < k),
        gateProd c z.1 j z.2 * Ucut c n j (field z.1 j z.2) := rfl
  rw [h]
  have hB : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => ‖z.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (contDiff_const.mul hB).add (ContDiff.sum fun j _ =>
    (contDiff_gateProd_joint c j).mul ((contDiff_Ucut c n j).comp (contDiff_field_joint j)))

/-! ## Smoothness in the point -/

theorem contDiff_gate (c : Consts) (Ξ : Coef n) (i : Lvl n) : ContDiff ℝ ∞ (gate c Ξ i) := by
  have h := (contDiff_gate_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

theorem contDiff_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    ContDiff ℝ ∞ (gateProd c Ξ i) := by
  have h := (contDiff_gateProd_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

/-- **Lemma 4.1.** The prefix potentials are smooth. -/
theorem contDiff_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : ContDiff ℝ ∞ (Vpre c Ξ k) := by
  have h := (contDiff_Vpre_joint c k).comp (contDiff_prodMk_right Ξ)
  exact h

lemma differentiable_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Differentiable ℝ (gateProd c Ξ i) :=
  (contDiff_gateProd c Ξ i).differentiable (by simp)

lemma differentiable_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : Differentiable ℝ (Vpre c Ξ k) :=
  (contDiff_Vpre c Ξ k).differentiable (by simp)

/-! ## Measurability of the gradients -/

/-- The gradient in the point of a jointly continuous function is a Borel function of the
parameter and the point. -/
lemma measurable_gradient_param {f : Coef n → Point (dn n) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Measurable fun z : Coef n × Point (dn n) => gradient (f z.1) z.2 := by
  have h1 : Measurable fun z : Coef n × Point (dn n) => fderiv ℝ (f z.1) z.2 :=
    measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun L : Point (dn n) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Point (dn n))).symm L :=
    (InnerProductSpace.toDual ℝ (Point (dn n))).symm.continuous.measurable
  have h3 := h2.comp h1
  exact h3

lemma measurable_gradient_Vpre (c : Consts) (k : ℕ) :
    Measurable fun z : Coef n × Point (dn n) => gradient (Vpre c z.1 k) z.2 :=
  measurable_gradient_param (f := fun Ξ => Vpre c Ξ k) (contDiff_Vpre_joint c k).continuous

lemma measurable_gradient_gateProd (c : Consts) (i : Lvl n) :
    Measurable fun z : Coef n × Point (dn n) => gradient (gateProd c z.1 i) z.2 :=
  measurable_gradient_param (f := fun Ξ => gateProd c Ξ i) (contDiff_gateProd_joint c i).continuous

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Gate.Prefix ====================

section

/-!
# The step from `V_{i-1}` to `V_i`, and the dependence on the coefficients of lower levels

Zhou, Suzuki, arXiv:2611.05813, §4.1 and Lemma 4.5 (p. 32): `V_i = V_{i-1} + A_i U_i(H_i)`, hence
`grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`; the gate product `A_i` is
nonnegative, so its gradient vanishes at its zeros; and `A_i`, `V_{i-1}` depend on the coefficient
vector only through its blocks of levels `< i`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Dependence on the coefficients -/

lemma fieldp_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : fieldp Ξ j p x = fieldp Ξ' j p x := by
  unfold fieldp
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.1 = (j, p)
  · rw [h k (by rw [hk])]
  · have h0 : feat j p x k = 0 := by
      show (if k.1 = (j, p) then _ else _) = _
      rw [if_neg hk]
    rw [h0, mul_zero, mul_zero]

lemma field_eq_sum (Ξ : Coef n) (j : Lvl n) (x : Point (dn n)) :
    field Ξ j x = ∑ p : Deg n, fieldp Ξ j p x := by
  unfold field fieldp featLevel
  rw [inner_sum]

lemma field_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (x : Point (dn n)) : field Ξ j x = field Ξ' j x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_congr h p x

lemma energy_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : energy Ξ j p x = energy Ξ' j p x := by
  unfold energy
  rw [fieldp_congr h p x]

/-- The gate of level `j` depends only on the coefficients of level `j`. -/
lemma gate_congr (c : Consts) {Ξ Ξ' : Coef n} {j : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k) : gate c Ξ j = gate c Ξ' j := by
  funext x
  rw [gate_eq, gate_eq]
  have e : coshSum c Ξ j x = coshSum c Ξ' j x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_congr h p x]
  rw [e]

/-- `A_i` depends only on the coefficients of levels `< i`. -/
lemma gateProd_congr (c : Consts) {Ξ Ξ' : Coef n} {i : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) : gateProd c Ξ i = gateProd c Ξ' i := by
  funext x
  unfold gateProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j < i := (Finset.mem_filter.1 hj).2
  rw [gate_congr c (fun k hk => h k (by rw [hk]; exact hji))]

/-- `Vpre c Ξ m` depends only on the coefficients of levels `< m`. -/
lemma Vpre_congr (c : Consts) {Ξ Ξ' : Coef n} {m : ℕ}
    (h : ∀ k : CIdx n, (k.1.1 : ℕ) < m → Ξ k = Ξ' k) : Vpre c Ξ m = Vpre c Ξ' m := by
  funext x
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ j x * Ucut c n j (field Ξ j x) =
      ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ' j x * Ucut c n j (field Ξ' j x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : (j : ℕ) < m := (Finset.mem_filter.1 hj).2
    have hA : gateProd c Ξ j = gateProd c Ξ' j :=
      gateProd_congr (i := j) c fun k hk => h k (lt_trans (Fin.lt_def.1 hk) hjm)
    have hF : field Ξ j x = field Ξ' j x :=
      field_congr (j := j) (fun k hk => h k (by rw [hk]; exact hjm)) x
    rw [hA, hF]
  show Bq x + _ = Bq x + _
  rw [hsum]

/-! ## One step of the potential -/

/-- `V_i = V_{i-1} + A_i U_i(H_i)`. -/
lemma Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Vpre c Ξ (i + 1) =
      fun x => Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) := by
  funext x
  unfold Vpre
  have hs : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Fin.ext h1)
    · rintro (h1 | h1)
      · rw [h1]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h1
  have hni : i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
    rw [Finset.mem_filter]
    exact fun h => lt_irrefl _ h.2
  rw [hs, Finset.sum_insert hni]
  ring

lemma inner_gradient {d : ℕ} (f : Point d → ℝ) (x v : Point d) :
    ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma differentiable_Ucut (c : Consts) (n i : ℕ) : Differentiable ℝ (Ucut c n i) :=
  (contDiff_Ucut c n i).differentiable (by simp)

/-- `grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`, at every point. -/
theorem gradient_Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x +
      (Ucut c n i (field Ξ i x) • gradient (gateProd c Ξ i) x +
        (gateProd c Ξ i x * deriv (Ucut c n i) (field Ξ i x)) • gradient (field Ξ i) x) := by
  have hV : HasFDerivAt (Vpre c Ξ i) (fderiv ℝ (Vpre c Ξ i) x) x :=
    (differentiable_Vpre c Ξ i x).hasFDerivAt
  have hA : HasFDerivAt (gateProd c Ξ i) (fderiv ℝ (gateProd c Ξ i) x) x :=
    (differentiable_gateProd c Ξ i x).hasFDerivAt
  have hH : HasFDerivAt (field Ξ i) (fderiv ℝ (field Ξ i) x) x :=
    (differentiable_field Ξ i x).hasFDerivAt
  have hU : HasDerivAt (Ucut c n i) (deriv (Ucut c n i) (field Ξ i x)) (field Ξ i x) :=
    (differentiable_Ucut c n i _).hasDerivAt
  have hUH : HasFDerivAt (fun y => Ucut c n i (field Ξ i y))
      (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) x :=
    hU.comp_hasFDerivAt x hH
  have hsum := hV.add (hA.mul hUH)
  have e : fderiv ℝ (Vpre c Ξ (i + 1)) x = fderiv ℝ (Vpre c Ξ i) x +
      (gateProd c Ξ i x • (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) +
        Ucut c n i (field Ξ i x) • fderiv ℝ (gateProd c Ξ i) x) := by
    rw [Vpre_succ]
    exact hsum.fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient, inner_gradient, inner_gradient, e]
  show fderiv ℝ (Vpre c Ξ i) x v +
    (gateProd c Ξ i x * (deriv (Ucut c n i) (field Ξ i x) * fderiv ℝ (field Ξ i) x v) +
      Ucut c n i (field Ξ i x) * fderiv ℝ (gateProd c Ξ i) x v) = _
  ring

/-- The gradient of the gate product vanishes at its zeros (it is nonnegative). -/
theorem gradient_gateProd_eq_zero (c : Consts) (Ξ : Coef n) (i : Lvl n) {x : Point (dn n)}
    (h : gateProd c Ξ i x = 0) : gradient (gateProd c Ξ i) x = 0 := by
  have hmin : IsLocalMin (gateProd c Ξ i) x := by
    show ∀ᶠ y in nhds x, gateProd c Ξ i x ≤ gateProd c Ξ i y
    refine Filter.Eventually.of_forall fun y => ?_
    rw [h]
    exact gateProd_nonneg c Ξ i y
  unfold gradient
  rw [hmin.fderiv_eq_zero, map_zero]

/-- `H_{i,p}(x) = C_i(x) F_{i,p}(x_i/‖x_i‖, …)`. -/
lemma fieldp_eq_Ccut_mul (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    fieldp Ξ i p x = Ccut i x * angF Ξ i p (dir x) := by
  have hR : Ccut i x * angF Ξ i p (dir x) =
      ∑ ι : Fin (p.1 * S n i) → Fin n, Ξ ⟨(i, p), ι⟩ *
        (Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι) := by
    unfold angF
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ => by ring
  rw [hR]
  unfold fieldp
  rw [inner_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single (i, p)]
  · refine Finset.sum_congr rfl fun ι _ => ?_
    show Ξ ⟨(i, p), ι⟩ * (if (i, p) = (i, p) then
      Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι else 0) = _
    rw [if_pos rfl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun ι _ => ?_
    show Ξ ⟨b, ι⟩ * (if b = (i, p) then
      Real.sqrt n * aa n b.1 b.2 * Ccut b.1 x * tensorPow b.1 b.2.1 (dir x) ι else 0) = 0
    rw [if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Gauss.Split ====================

section

/-!
# Splitting off one coordinate of a standard Gaussian

For a unit vector `e` of a finite-dimensional Euclidean space `E` and `G ∼ N(0, I_E)`, the
coordinate `⟨e, G⟩` is `N(0, 1)` and independent of the rest `G − ⟨e, G⟩ e`. This is the one-step
form of the Gaussian conditioning lemma (Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4, p. 17).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cov_inner_stdGaussian (x y : E) :
    cov[fun u : E => ⟪x, u⟫, fun u : E => ⟪y, u⟫; stdGaussian E] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- The coordinate along a unit vector and the orthogonal remainder, as one linear map. -/
noncomputable def splitMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma splitMap_apply (e G : E) : splitMap e G = (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
  simp [splitMap, innerSL_apply_apply]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
  have hpair : HasGaussianLaw (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (splitMap e)
    simpa using h
  have hind : IndepFun (fun G : E => ⟪e, G⟫) (fun G : E => G - ⟪e, G⟫ • e) (stdGaussian E) := by
    refine hpair.indepFun_of_covariance_inner fun x y => ?_
    have h1 : (fun G : E => ⟪x, ⟪e, G⟫⟫) = fun G : E => ⟪x • e, G⟫ := by
      funext G
      rw [real_inner_smul_left]
      simp [mul_comm]
    have h2 : (fun G : E => ⟪y, G - ⟪e, G⟫ • e⟫) = fun G : E => ⟪y - ⟪y, e⟫ • e, G⟫ := by
      funext G
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hX1 : (stdGaussian E).map (fun G : E => ⟪e, G⟫) = gaussianReal 0 1 := by
    have hfun : (fun G : E => ⟪e, G⟫) = ⇑(innerSL ℝ e) := by
      funext G; rw [innerSL_apply_apply]
    have hgl : HasGaussianLaw (⇑(innerSL ℝ e)) (stdGaussian E) := by
      rw [← hfun]; exact hpair.fst
    rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [hmap, hX1]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Glue ====================

section

/-!
# Gluing two independent standard Gaussians along an orthogonal projection

For an orthogonal projection `P` of a finite-dimensional Euclidean space `E` and independent
`G', G ∼ N(0, I_E)`, the vector `P G' + (G − P G)` is again `N(0, I_E)`: under `N(0, I_E)` the
parts `P G` and `G − P G` are independent, being jointly Gaussian and uncorrelated.

This is used to supply part of the coefficients from the seed of an algorithm (Zhou, Suzuki,
arXiv:2611.05813, proofs of Lemma 5.10 and Lemma 5.11, pp. 46–47).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The two parts of a standard Gaussian along an orthogonal projection are independent. -/
theorem indepFun_proj (P : E →L[ℝ] E) (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hidem : ∀ x : E, P (P x) = P x) :
    IndepFun (fun G : E => P G) (fun G : E => G - P G) (stdGaussian E) := by
  have hpair : HasGaussianLaw (fun G : E => (P G, G - P G)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
      (P.prod (ContinuousLinearMap.id ℝ E - P))
    simpa using h
  refine hpair.indepFun_of_covariance_inner fun x y => ?_
  have h1 : (fun G : E => ⟪x, P G⟫) = fun G : E => ⟪P x, G⟫ := by
    funext G
    rw [hsa]
  have h2 : (fun G : E => ⟪y, G - P G⟫) = fun G : E => ⟪y - P y, G⟫ := by
    funext G
    rw [inner_sub_right, inner_sub_left, hsa]
  rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, ← hsa (P x) y, hidem, sub_self]

/-- **Gluing.** -/
theorem stdGaussian_glue (P : E →L[ℝ] E) (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hidem : ∀ x : E, P (P x) = P x) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      stdGaussian E := by
  have hP : Measurable fun G : E => P G := P.continuous.measurable
  have hR : Measurable fun G : E => G - P G := measurable_id.sub hP
  have hind := indepFun_proj P hsa hidem
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hR.aemeasurable).1 hind
  have hadd : Measurable fun p : E × E => p.1 + p.2 := measurable_fst.add measurable_snd
  have h1 : (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map (fun G : E => P G) (fun G : E => G - P G) := rfl
  rw [h1, ← Measure.map_map hadd (hP.prodMap hR), ← Measure.map_prod_map _ _ hP hR, ← hmap,
    Measure.map_map hadd (hP.prodMk hR)]
  have h2 : ((fun p : E × E => p.1 + p.2) ∘ fun G : E => (P G, G - P G)) = id := by
    funext G
    simp
  rw [h2, Measure.map_id]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Rec.Blocks ====================

section

/-!
# The coefficients below a level, and gluing

Zhou, Suzuki, arXiv:2611.05813, proofs of Lemma 5.10 and Lemma 5.11 (pp. 46–47): the
coefficients `Ξ_{<i}` of the levels below `i` are supplied by the seed of a simulating algorithm.

`lowProj i` keeps the blocks of the levels below `i`; it is an orthogonal projection of the
coefficient space. For independent `Ξ', Ξ ∼ µ_n`, the vector `glue i (Ξ', Ξ)` with the blocks
below `i` of `Ξ'` and the other blocks of `Ξ` has law `µ_n` (`map_glue`).
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gauss

variable {n : ℕ}

/-- The blocks of the levels below `i`. -/
noncomputable def lowProj (i : Lvl n) : Coef n →L[ℝ] Coef n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun k : CIdx n => if k.1.1 < i then X k else 0
      map_add' := fun X Y => by
        ext k
        by_cases h : k.1.1 < i <;> simp [h]
      map_smul' := fun r X => by
        ext k
        by_cases h : k.1.1 < i <;> simp [h] }

lemma lowProj_apply (i : Lvl n) (X : Coef n) (k : CIdx n) :
    lowProj i X k = if k.1.1 < i then X k else 0 := rfl

lemma lowProj_selfAdj (i : Lvl n) (X Y : Coef n) : ⟪lowProj i X, Y⟫ = ⟪X, lowProj i Y⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lowProj_apply, lowProj_apply]
  by_cases h : k.1.1 < i <;> simp [h]

lemma lowProj_idem (i : Lvl n) (X : Coef n) : lowProj i (lowProj i X) = lowProj i X := by
  ext k
  rw [lowProj_apply, lowProj_apply]
  by_cases h : k.1.1 < i <;> simp [h]

/-- The blocks below `i` of the first vector and the other blocks of the second. -/
noncomputable def glue (i : Lvl n) (z : Coef n × Coef n) : Coef n :=
  lowProj i z.1 + (z.2 - lowProj i z.2)

lemma glue_apply_low (i : Lvl n) (z : Coef n × Coef n) {k : CIdx n} (hk : k.1.1 < i) :
    glue i z k = z.1 k := by
  simp only [glue, PiLp.add_apply, PiLp.sub_apply, lowProj_apply, if_pos hk]
  ring

lemma glue_apply_high (i : Lvl n) (z : Coef n × Coef n) {k : CIdx n} (hk : ¬ k.1.1 < i) :
    glue i z k = z.2 k := by
  simp only [glue, PiLp.add_apply, PiLp.sub_apply, lowProj_apply, if_neg hk]
  ring

lemma measurable_glue (i : Lvl n) : Measurable (glue (n := n) i) :=
  ((lowProj i).continuous.measurable.comp measurable_fst).add
    (measurable_snd.sub ((lowProj i).continuous.measurable.comp measurable_snd))

/-- **Gluing preserves the coefficient law.** -/
theorem map_glue (i : Lvl n) : ((mu n).prod (mu n)).map (glue i) = mu n :=
  stdGaussian_glue (lowProj i) (lowProj_selfAdj i) (lowProj_idem i)

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Active ====================

section

/-!
# The active-query simulation

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 5.10 (p. 46). An algorithm querying the prefix
potential `V_i` is run by an algorithm whose seed carries the coefficients below level `i` and
whose oracle is the field of level `i`: an inactive query (`A_i(y) = 0`) is answered from the
seed (Lemma 4.5 (3)) and the oracle is queried at the origin, an active query is answered from
the seed and one query to the field at `y` (Lemma 4.5 (4)). The coefficients are the shifted
ones, `Ξ − shift(x0)`.

`SimData` collects the two simulation maps of Lemma 4.5 at level `i`.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## A seed with an extra component -/

/-- The same algorithm with a seed that carries an extra coefficient vector. -/
def liftSeed (A : FieldAlg n O q) : FieldAlg n (O × Coef n) q where
  query := fun t z => A.query t (z.1.1, z.2)
  out := fun z => A.out (z.1.1, z.2)
  query_measurable := fun t =>
    (A.query_measurable t).comp (measurable_fst.fst.prodMk measurable_snd)
  out_measurable := A.out_measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  query_nonanticipating := fun t w r r' h => A.query_nonanticipating t w.1 r r' h

lemma liftSeed_replies (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O) (Ξ' : Coef n) :
    (liftSeed A).replies f (w, Ξ') = A.replies f w :=
  replies_eq_of_fixed (liftSeed A) f (w, Ξ') fun t => replies_fixed A f w t

lemma liftSeed_output (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O) (Ξ' : Coef n) :
    (liftSeed A).output f (w, Ξ') = A.output f w := by
  show A.out (w, (liftSeed A).replies f (w, Ξ')) = A.out (w, A.replies f w)
  rw [liftSeed_replies]

lemma liftSeed_queries (A : FieldAlg n O q) (f : Point (dn n) → ℝ) (w : O) (Ξ' : Coef n)
    (t : Fin q) : (liftSeed A).queries f (w, Ξ') t = A.queries f w t := by
  show A.query t (w, (liftSeed A).replies f (w, Ξ')) = A.query t (w, A.replies f w)
  rw [liftSeed_replies]

/-! ## The simulation maps of Lemma 4.5 -/

/-- The simulation maps of Lemma 4.5 (4) and (3) at level `i`. -/
structure SimData (c : Consts) (i : Lvl n) where
  sim : Coef n × Point (dn n) × (ℝ × Point (dn n)) → ℝ × Point (dn n)
  sim0 : Coef n × Point (dn n) → ℝ × Point (dn n)
  sim_meas : Measurable sim
  sim0_meas : Measurable sim0
  sim_congr : ∀ Ξ Ξ' : Coef n, (∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) →
    ∀ x r, sim (Ξ, x, r) = sim (Ξ', x, r)
  sim0_congr : ∀ Ξ Ξ' : Coef n, (∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) →
    ∀ x, sim0 (Ξ, x) = sim0 (Ξ', x)
  sim_spec : ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gateProd c Ξ i x →
    sim (Ξ, x, (field Ξ i x, gradient (field Ξ i) x)) =
      (Vpre c Ξ (i + 1) x, gradient (Vpre c Ξ (i + 1)) x)
  sim0_spec : ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
    sim0 (Ξ, x) = (Vpre c Ξ (i + 1) x, gradient (Vpre c Ξ (i + 1)) x)

lemma measurableSet_active (c : Consts) (x0 : Point (dn n)) (i : Lvl n) :
    MeasurableSet {z : (O × Coef n) × Point (dn n) | 0 < gateProd c (z.1.2 - shift c x0) i z.2} := by
  have hpair : Continuous fun z : Coef n × Point (dn n) => ((z.1 - shift c x0, z.2) :
      Coef n × Point (dn n)) := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hg : Continuous fun z : Coef n × Point (dn n) => gateProd c (z.1 - shift c x0) i z.2 := by
    have h := (contDiff_gateProd_joint c i).continuous.comp hpair
    exact h
  have hm : Measurable fun z : (O × Coef n) × Point (dn n) =>
      gateProd c (z.1.2 - shift c x0) i z.2 := by
    have h := hg.measurable.comp (measurable_fst.snd.prodMk measurable_snd :
      Measurable fun z : (O × Coef n) × Point (dn n) => ((z.1.2, z.2) : Coef n × Point (dn n)))
    exact h
  exact measurableSet_lt measurable_const hm

open Classical in
/-- The translation of the oracle of `V_i` into the oracle of the field of level `i`, with the
coefficients below `i` taken from the seed. -/
noncomputable def activeTrans (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (D : SimData c i)
    (O : Type) [MeasurableSpace O] : Trans n (O × Coef n) where
  S := fun z => if 0 < gateProd c (z.1.2 - shift c x0) i z.2 then z.2 else 0
  T := fun z => if 0 < gateProd c (z.1.2 - shift c x0) i z.2.1 then
    D.sim (z.1.2 - shift c x0, z.2.1, z.2.2) else D.sim0 (z.1.2 - shift c x0, z.2.1)
  S_meas := Measurable.ite (measurableSet_active c x0 i) measurable_snd measurable_const
  T_meas := by
    have hset : MeasurableSet {z : (O × Coef n) × Point (dn n) × (ℝ × Point (dn n)) |
        0 < gateProd c (z.1.2 - shift c x0) i z.2.1} :=
      (measurable_fst.prodMk measurable_snd.fst :
        Measurable fun z : (O × Coef n) × Point (dn n) × (ℝ × Point (dn n)) =>
          ((z.1, z.2.1) : (O × Coef n) × Point (dn n))) (measurableSet_active c x0 i)
    have hΞ : Measurable fun z : (O × Coef n) × Point (dn n) × (ℝ × Point (dn n)) =>
        z.1.2 - shift c x0 := measurable_fst.snd.sub measurable_const
    have h1 : Measurable fun z : (O × Coef n) × Point (dn n) × (ℝ × Point (dn n)) =>
        D.sim (z.1.2 - shift c x0, z.2.1, z.2.2) :=
      D.sim_meas.comp (hΞ.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))
    have h2 : Measurable fun z : (O × Coef n) × Point (dn n) × (ℝ × Point (dn n)) =>
        D.sim0 (z.1.2 - shift c x0, z.2.1) :=
      D.sim0_meas.comp (hΞ.prodMk measurable_snd.fst)
    exact Measurable.ite hset h1 h2

/-- The translation is correct when the seed carries the coefficients below `i`. -/
lemma activeTrans_spec (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (D : SimData c i) (w : O)
    {Ξ' Ξh : Coef n} (hlow : ∀ k : CIdx n, k.1.1 < i → Ξ' k = Ξh k) (y : Point (dn n)) :
    (Vpre c (Ξh - shift c x0) (i + 1) y, gradient (Vpre c (Ξh - shift c x0) (i + 1)) y) =
      (activeTrans c x0 i D O).T ((w, Ξ'), y,
        (field (Ξh - shift c x0) i ((activeTrans c x0 i D O).S ((w, Ξ'), y)),
          gradient (field (Ξh - shift c x0) i) ((activeTrans c x0 i D O).S ((w, Ξ'), y)))) := by
  classical
  have hlow' : ∀ k : CIdx n, k.1.1 < i → (Ξ' - shift c x0) k = (Ξh - shift c x0) k :=
    fun k hk => by rw [PiLp.sub_apply, PiLp.sub_apply, hlow k hk]
  have hgp : gateProd c (Ξ' - shift c x0) i = gateProd c (Ξh - shift c x0) i :=
    gateProd_congr c hlow'
  by_cases hact : 0 < gateProd c (Ξ' - shift c x0) i y
  · have hS : (activeTrans c x0 i D O).S ((w, Ξ'), y) = y := if_pos hact
    have hT : ∀ r, (activeTrans c x0 i D O).T ((w, Ξ'), y, r) =
        D.sim (Ξ' - shift c x0, y, r) := fun r => if_pos hact
    rw [hS, hT, D.sim_congr _ _ hlow']
    rw [hgp] at hact
    exact (D.sim_spec _ y hact).symm
  · have hT : ∀ r, (activeTrans c x0 i D O).T ((w, Ξ'), y, r) =
        D.sim0 (Ξ' - shift c x0, y) := fun r => if_neg hact
    rw [hT, D.sim0_congr _ _ hlow']
    rw [hgp] at hact
    have hzero : gateProd c (Ξh - shift c x0) i y = 0 :=
      le_antisymm (not_lt.1 hact) (gateProd_nonneg c _ i y)
    exact (D.sim0_spec _ y hzero).symm

/-- The simulating algorithm: seed `(ω, Ξ')`, oracle the field of level `i`. -/
noncomputable def activeAlg (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (D : SimData c i)
    (A : FieldAlg n O q) : FieldAlg n (O × Coef n) q :=
  simAlg (liftSeed A) (activeTrans c x0 i D O)

/-- **The simulation reproduces the output.** -/
theorem activeAlg_output (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (D : SimData c i)
    (A : FieldAlg n O q) (w : O) {Ξ' Ξh : Coef n}
    (hlow : ∀ k : CIdx n, k.1.1 < i → Ξ' k = Ξh k) :
    (activeAlg c x0 i D A).output (field (Ξh - shift c x0) i) (w, Ξ') =
      A.output (Vpre c (Ξh - shift c x0) (i + 1)) w := by
  unfold activeAlg
  rw [simAlg_output (liftSeed A) _ (Vpre c (Ξh - shift c x0) (i + 1)) _ (w, Ξ')
    fun y => activeTrans_spec c x0 i D w hlow y, liftSeed_output]

open Classical in
/-- **The queries of the simulation are the active queries**, the others being the origin. -/
theorem activeAlg_queries (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (D : SimData c i)
    (A : FieldAlg n O q) (w : O) {Ξ' Ξh : Coef n}
    (hlow : ∀ k : CIdx n, k.1.1 < i → Ξ' k = Ξh k) (t : Fin q) :
    (activeAlg c x0 i D A).queries (field (Ξh - shift c x0) i) (w, Ξ') t =
      if 0 < gateProd c (Ξ' - shift c x0) i (A.queries (Vpre c (Ξh - shift c x0) (i + 1)) w t)
      then A.queries (Vpre c (Ξh - shift c x0) (i + 1)) w t else 0 := by
  unfold activeAlg
  rw [simAlg_queries (liftSeed A) _ (Vpre c (Ξh - shift c x0) (i + 1)) _ (w, Ξ')
    (fun y => activeTrans_spec c x0 i D w hlow y) t, liftSeed_queries]
  rfl

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Prefix ====================

section

/-!
# Fact 14 for an algorithm querying a prefix potential

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.10 (p. 46) and Fact 14 (p. 64). Let an algorithm make
`q ≤ Q` queries to `V^Ξ_i`, `Ξ = Ξ~ − shift(x0)`, with a seed independent of `Ξ~`. Outside an
event of probability `ζ`, an output `Z` with `G^Ξ_i(Z) > 0` and `d_i(Z, x0) ≥ ρ_*` has two
*active* queries with positive cutoffs, close to `Z` and separated (`ActivePair`).

The coefficients below level `i` are moved into the seed: `Ξ~ = glue i (Ξ', Ξ~~)` with
independent copies, the algorithm becomes the active-query simulation with seed `(ω, Ξ')`
querying the field of level `i` of `Ξ~~ − shift(x0)`, and `fieldFact_prob` applies.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate SampQueryLB.Dev.Mass

variable {n : ℕ}

/-- Two active queries with positive cutoffs, close to `Z` and separated from each other. -/
def ActivePair (c : Consts) (Ξ : Coef n) (i : Lvl n) (Z : Point (dn n)) {q : ℕ}
    (y : Fin q → Point (dn n)) : Prop :=
  ∃ j1 j2 : Fin q, 0 < gateProd c Ξ i (y j1) ∧ 0 < gateProd c Ξ i (y j2) ∧
    0 < Ccut i Z * Ccut i (y j1) ∧ 0 < Ccut i Z * Ccut i (y j2) ∧
    dproj i Z (y j1) ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16) ∧
    dproj i Z (y j2) ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16) ∧
    ((QQ n : ℝ) ^ 32)⁻¹ < dproj i (y j1) (y j2)

lemma Ccut_zero (i : Lvl n) : Ccut i (0 : Point (dn n)) = 0 := by
  by_contra h
  have hb := blk_ne_zero_of_Ccut_ne h (l := i) le_rfl
  apply hb
  ext a
  rfl

/-- Moving the first of three integrals to the last position. -/
lemma lintegral3_rotate {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) [SFinite μa]
    [SFinite μb] [SFinite μc] {F : β × γ × α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F (b, c, a) ∂μc ∂μb ∂μa = ∫⁻ b, ∫⁻ c, ∫⁻ a, F (b, c, a) ∂μa ∂μc ∂μb := by
  have hm1 : Measurable fun p : (α × β) × γ => F (p.1.2, p.2, p.1.1) :=
    hF.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
  have hm2 : Measurable (Function.uncurry fun (a : α) (b : β) => ∫⁻ c, F (b, c, a) ∂μc) :=
    hm1.lintegral_prod_right'
  have h1 : ∫⁻ a, ∫⁻ b, ∫⁻ c, F (b, c, a) ∂μc ∂μb ∂μa =
      ∫⁻ b, ∫⁻ a, ∫⁻ c, F (b, c, a) ∂μc ∂μa ∂μb := lintegral_lintegral_swap hm2.aemeasurable
  rw [h1]
  refine lintegral_congr fun b => ?_
  have hm3 : Measurable (Function.uncurry fun (a : α) (c : γ) => F (b, c, a)) :=
    hF.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact lintegral_lintegral_swap hm3.aemeasurable

variable {O : Type} [MeasurableSpace O] {q : ℕ}

/-- The first-order replies of the shifted prefix potentials are jointly Borel. -/
lemma measurable_reply_prefix (c : Consts) (x0 : Point (dn n)) (k : ℕ) :
    Measurable fun z : Coef n × Point (dn n) =>
      (Vpre c (z.1 - shift c x0) k z.2, gradient (Vpre c (z.1 - shift c x0) k) z.2) := by
  have hpair : Measurable fun z : Coef n × Point (dn n) =>
      ((z.1 - shift c x0, z.2) : Coef n × Point (dn n)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have h1 := (contDiff_Vpre_joint (n := n) c k).continuous.measurable.comp hpair
  have h2 := (measurable_gradient_Vpre (n := n) c k).comp hpair
  have h := h1.prodMk h2
  exact h

/-- The event of a distant successful output without an active pair is Borel. -/
lemma measurableSet_prefixEvent (c : Consts) (x0 : Point (dn n)) (i : Lvl n)
    (A : FieldAlg n O q) :
    MeasurableSet {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) x0 ∧
      ¬ ActivePair c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} := by
  have hrep := measurable_reply_prefix (n := n) c x0 (i + 1)
  have hZ : Measurable fun z : Coef n × O => A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2 :=
    measurable_output A (f := fun Ξ : Coef n => Vpre c (Ξ - shift c x0) (i + 1)) hrep
  have hy : ∀ t : Fin q, Measurable fun z : Coef n × O =>
      A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 t := fun t =>
    measurable_queries A (f := fun Ξ : Coef n => Vpre c (Ξ - shift c x0) (i + 1)) hrep t
  have hΞ : Measurable fun z : Coef n × O => z.1 - shift c x0 := measurable_fst.sub measurable_const
  have hgate : Measurable fun z : Coef n × O =>
      gate c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) := by
    have h := (contDiff_gate_joint (n := n) c i).continuous.measurable.comp (hΞ.prodMk hZ)
    exact h
  have hgp : ∀ t : Fin q, Measurable fun z : Coef n × O =>
      gateProd c (z.1 - shift c x0) i (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 t) := by
    intro t
    have h := (contDiff_gateProd_joint (n := n) c i).continuous.measurable.comp (hΞ.prodMk (hy t))
    exact h
  have hC : Measurable (Ccut (n := n) i) := (contDiff_Ccut i).continuous.measurable
  have hpsi := measurable_psi (n := n) i
  have hdp : ∀ {f g : Coef n × O → Point (dn n)}, Measurable f → Measurable g →
      Measurable fun z => dproj i (f z) (g z) := by
    intro f g hf hg
    unfold dproj
    exact ((hpsi.comp hf).sub (hpsi.comp hg)).norm.min ((hpsi.comp hf).add (hpsi.comp hg)).norm
  have h1 : MeasurableSet {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} :=
    measurableSet_lt measurable_const hgate
  have h2 : MeasurableSet {z : Coef n × O |
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) x0} :=
    measurableSet_le measurable_const (hdp hZ measurable_const)
  have hpair : MeasurableSet {z : Coef n × O |
      ActivePair c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} := by
    have e : {z : Coef n × O |
        ActivePair c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
          (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} =
        Set.iUnion fun j1 : Fin q => Set.iUnion fun j2 : Fin q => {z : Coef n × O |
          0 < gateProd c (z.1 - shift c x0) i
            (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j1) ∧
          0 < gateProd c (z.1 - shift c x0) i
            (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j2) ∧
          0 < Ccut i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) *
            Ccut i (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j1) ∧
          0 < Ccut i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) *
            Ccut i (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j2) ∧
          dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
            (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j1) ^ 2 <
              1 / (5 * (QQ n : ℝ) ^ 16) ∧
          dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
            (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j2) ^ 2 <
              1 / (5 * (QQ n : ℝ) ^ 16) ∧
          ((QQ n : ℝ) ^ 32)⁻¹ < dproj i (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j1)
            (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2 j2)} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      rfl
    rw [e]
    refine MeasurableSet.iUnion fun j1 => MeasurableSet.iUnion fun j2 => ?_
    exact (measurableSet_lt measurable_const (hgp j1)).inter
      ((measurableSet_lt measurable_const (hgp j2)).inter
        ((measurableSet_lt measurable_const ((hC.comp hZ).mul (hC.comp (hy j1)))).inter
          ((measurableSet_lt measurable_const ((hC.comp hZ).mul (hC.comp (hy j2)))).inter
            ((measurableSet_lt ((hdp hZ (hy j1)).pow_const 2) measurable_const).inter
              ((measurableSet_lt ((hdp hZ (hy j2)).pow_const 2) measurable_const).inter
                (measurableSet_lt measurable_const (hdp (hy j1) (hy j2))))))))
  exact h1.inter (h2.inter hpair.compl)

open Classical in
/-- A good pair among the queries of the simulation is an active pair of the original run. -/
lemma activePair_of_goodPair (c : Consts) {Ξa Ξb : Coef n} {i : Lvl n} {Z : Point (dn n)}
    (y : Fin q → Point (dn n)) (hgp : gateProd c Ξa i = gateProd c Ξb i)
    (h : GoodPair i Z fun t => if 0 < gateProd c Ξa i (y t) then y t else 0) :
    ActivePair c Ξb i Z y := by
  obtain ⟨j1, j2, hc1, hc2, hd1, hd2, hsep⟩ := h
  have hact : ∀ j : Fin q,
      0 < Ccut i Z * Ccut i (if 0 < gateProd c Ξa i (y j) then y j else 0) →
        0 < gateProd c Ξa i (y j) := by
    intro j hc
    by_contra hneg
    rw [if_neg hneg, Ccut_zero, mul_zero] at hc
    exact lt_irrefl _ hc
  have h1 := hact j1 hc1
  have h2 := hact j2 hc2
  simp only [if_pos h1, if_pos h2] at hc1 hc2 hd1 hd2 hsep
  rw [hgp] at h1 h2
  exact ⟨j1, j2, h1, h2, hc1, hc2, hd1, hd2, hsep⟩

/-- **Fact 14 for a prefix potential.** -/
theorem prefixFact (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) (hQ : 4 ≤ QQ n) (hq1 : 1 ≤ q) (hqQ : q ≤ QQ n)
    (h45 : ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ i x →
      Ccut i x = 1 ∧ ∀ p : Deg n, |energy Ξ i p x + beta c n i| < epsG * beta c n i)
    (D : SimData c i) (μO : Measure O) [IsProbabilityMeasure μO] (A : FieldAlg n O q)
    {ζ err : ℝ} (herr : err ≤ beta c n i / 20) (B : Fin q → (O × Coef n) × Replies n q → ℝ)
    (h6 : ((mu n).prod (μO.prod (mu n))) {z | ¬ ∀ p : Deg n,
      |energy z.1 i p ((simAlg (activeAlg c x0 i D A) (shiftTrans c x0 i (O × Coef n))).output
          (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q,
          B t (z.2, (simAlg (activeAlg c x0 i D A) (shiftTrans c x0 i (O × Coef n))).replies
            (field z.1 i) z.2) *
            Tnode i ((simAlg (activeAlg c x0 i D A) (shiftTrans c x0 i (O × Coef n))).output
              (field z.1 i) z.2)
              ((simAlg (activeAlg c x0 i D A) (shiftTrans c x0 i (O × Coef n))).queries
                (field z.1 i) z.2 t) ^ (p.1 - 1)| ≤ err} ≤ ENNReal.ofReal ζ) :
    ((mu n).prod μO) {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) x0 ∧
      ¬ ActivePair c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} ≤ ENNReal.ofReal ζ := by
  classical
  have hμ := isProbabilityMeasure_mu n
  have hEv := measurableSet_prefixEvent c x0 i A
  obtain ⟨Ev, hEvdef⟩ : ∃ Ev : Set (Coef n × O), Ev = {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2) x0 ∧
      ¬ ActivePair c (z.1 - shift c x0) i (A.output (Vpre c (z.1 - shift c x0) (i + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) (i + 1)) z.2)} := ⟨_, rfl⟩
  rw [← hEvdef] at hEv ⊢
  -- the event of the simulation
  obtain ⟨F, hFdef⟩ : ∃ F : Set (Coef n × (O × Coef n)), F = {z |
      0 < gate c (z.1 - shift c x0) i
        ((activeAlg c x0 i D A).output (field (z.1 - shift c x0) i) z.2) ∧
      rhoStar n ≤ dproj i ((activeAlg c x0 i D A).output (field (z.1 - shift c x0) i) z.2) x0 ∧
      ¬ GoodPair i ((activeAlg c x0 i D A).output (field (z.1 - shift c x0) i) z.2)
        ((activeAlg c x0 i D A).queries (field (z.1 - shift c x0) i) z.2)} := ⟨_, rfl⟩
  have hF : ((mu n).prod (μO.prod (mu n))) F ≤ ENNReal.ofReal ζ := by
    rw [hFdef]
    exact fieldFact_prob c hn hβ hx0 hQ hq1 hqQ h45 (μO.prod (mu n)) (activeAlg c x0 i D A)
      herr B h6
  -- pointwise
  have hpt : ∀ (Ξ' Ξt : Coef n) (w : O), (glue i (Ξ', Ξt), w) ∈ Ev → (Ξt, (w, Ξ')) ∈ F := by
    intro Ξ' Ξt w hmem
    rw [hEvdef] at hmem
    obtain ⟨hg, hfar, hno⟩ := hmem
    have hlow : ∀ k : CIdx n, k.1.1 < i → Ξ' k = glue i (Ξ', Ξt) k := fun k hk =>
      (glue_apply_low i (Ξ', Ξt) hk).symm
    have hblock : ∀ k : CIdx n, k.1.1 = i →
        (glue i (Ξ', Ξt) - shift c x0) k = (Ξt - shift c x0) k := fun k hk => by
      rw [PiLp.sub_apply, PiLp.sub_apply, glue_apply_high i (Ξ', Ξt) (by rw [hk]; exact lt_irrefl i)]
    have hfield : field (glue i (Ξ', Ξt) - shift c x0) i = field (Ξt - shift c x0) i :=
      funext fun x => field_congr hblock x
    have hgate : gate c (glue i (Ξ', Ξt) - shift c x0) i = gate c (Ξt - shift c x0) i :=
      gate_congr c hblock
    have hgp : gateProd c (Ξ' - shift c x0) i = gateProd c (glue i (Ξ', Ξt) - shift c x0) i :=
      gateProd_congr c fun k hk => by rw [PiLp.sub_apply, PiLp.sub_apply, hlow k hk]
    have hout := activeAlg_output c x0 i D A w hlow
    have hqs := fun t => activeAlg_queries c x0 i D A w hlow t
    rw [hfield] at hout hqs
    rw [hFdef]
    refine ⟨?_, ?_, fun hgood => hno ?_⟩
    · show 0 < gate c (Ξt - shift c x0) i
        ((activeAlg c x0 i D A).output (field (Ξt - shift c x0) i) (w, Ξ'))
      rw [hout, ← hgate]
      exact hg
    · show rhoStar n ≤ dproj i
        ((activeAlg c x0 i D A).output (field (Ξt - shift c x0) i) (w, Ξ')) x0
      rw [hout]
      exact hfar
    · have hgood' : GoodPair i
          ((activeAlg c x0 i D A).output (field (Ξt - shift c x0) i) (w, Ξ'))
          ((activeAlg c x0 i D A).queries (field (Ξt - shift c x0) i) (w, Ξ')) := hgood
      rw [hout, funext hqs] at hgood'
      exact activePair_of_goodPair c _ hgp hgood'
  -- a measurable superset of the event of the simulation
  obtain ⟨H, hHdef⟩ : ∃ H : Set (Coef n × (O × Coef n)),
      H = toMeasurable ((mu n).prod (μO.prod (mu n))) F := ⟨_, rfl⟩
  have hHm : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_toMeasurable _ _
  have hFH : F ⊆ H := by
    rw [hHdef]
    exact subset_toMeasurable _ _
  have hHle : ((mu n).prod (μO.prod (mu n))) H ≤ ENNReal.ofReal ζ := by
    rw [hHdef, measure_toMeasurable]
    exact hF
  have hind : Measurable (H.indicator (1 : Coef n × (O × Coef n) → ℝ≥0∞)) :=
    measurable_one.indicator hHm
  -- the measure of the event through the glued coefficients
  have h1 : ((mu n).prod μO) Ev =
      ∫⁻ Ξ', ∫⁻ Ξt, μO (Prod.mk (glue i (Ξ', Ξt)) ⁻¹' Ev) ∂mu n ∂mu n := by
    have hg : Measurable fun Ξ : Coef n => μO (Prod.mk Ξ ⁻¹' Ev) :=
      measurable_measure_prodMk_left hEv
    rw [Measure.prod_apply hEv]
    conv_lhs => rw [← map_glue i]
    rw [lintegral_map hg (measurable_glue i)]
    exact lintegral_prod (fun a : Coef n × Coef n => μO (Prod.mk (glue i a) ⁻¹' Ev))
      (hg.comp (measurable_glue i)).aemeasurable
  have h2 : ∀ Ξ' Ξt : Coef n, μO (Prod.mk (glue i (Ξ', Ξt)) ⁻¹' Ev) ≤
      ∫⁻ w, H.indicator 1 (Ξt, (w, Ξ')) ∂μO := by
    intro Ξ' Ξt
    have hsec : MeasurableSet {w : O | (Ξt, (w, Ξ')) ∈ H} :=
      (measurable_const.prodMk (measurable_id.prodMk measurable_const) :
        Measurable fun w : O => ((Ξt, (w, Ξ')) : Coef n × (O × Coef n))) hHm
    have hsub : Prod.mk (glue i (Ξ', Ξt)) ⁻¹' Ev ⊆ {w : O | (Ξt, (w, Ξ')) ∈ H} := fun w hw =>
      hFH (hpt Ξ' Ξt w hw)
    calc μO (Prod.mk (glue i (Ξ', Ξt)) ⁻¹' Ev) ≤ μO {w : O | (Ξt, (w, Ξ')) ∈ H} :=
          measure_mono hsub
      _ = ∫⁻ w, {w : O | (Ξt, (w, Ξ')) ∈ H}.indicator 1 w ∂μO := (lintegral_indicator_one hsec).symm
      _ = ∫⁻ w, H.indicator 1 (Ξt, (w, Ξ')) ∂μO := rfl
  have h3 : ∫⁻ Ξ', ∫⁻ Ξt, ∫⁻ w, H.indicator 1 (Ξt, (w, Ξ')) ∂μO ∂mu n ∂mu n =
      ((mu n).prod (μO.prod (mu n))) H := by
    rw [lintegral3_rotate (mu n) (mu n) μO hind, Measure.prod_apply hHm]
    refine lintegral_congr fun Ξt => ?_
    have hHt : MeasurableSet (Prod.mk Ξt ⁻¹' H) := measurable_prodMk_left hHm
    rw [Measure.prod_apply hHt]
    refine lintegral_congr fun w => ?_
    have hHw : MeasurableSet (Prod.mk w ⁻¹' (Prod.mk Ξt ⁻¹' H)) := measurable_prodMk_left hHt
    rw [← lintegral_indicator_one hHw]
    rfl
  calc ((mu n).prod μO) Ev
      = ∫⁻ Ξ', ∫⁻ Ξt, μO (Prod.mk (glue i (Ξ', Ξt)) ⁻¹' Ev) ∂mu n ∂mu n := h1
    _ ≤ ∫⁻ Ξ', ∫⁻ Ξt, ∫⁻ w, H.indicator 1 (Ξt, (w, Ξ')) ∂μO ∂mu n ∂mu n :=
        lintegral_mono fun Ξ' => lintegral_mono fun Ξt => h2 Ξ' Ξt
    _ = ((mu n).prod (μO.prod (mu n))) H := h3
    _ ≤ ENNReal.ofReal ζ := hHle

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Sim ====================

section

/-!
# The candidate simulation: checks, failure, admitted points

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 5.11, *The candidate simulation* (p. 46). A
candidate is a terminal index `τ` and a set `S` of earlier indices; the indices of `S ∪ {τ}`
are labelled local, the others far. At each round the proposed point is compared with the earlier
points of the opposite label: if some pair has positive cutoffs `C_i` and `d_i`-distance below
`r`, the simulation fails, and from then on its points are the origin and its replies `(0, 0)`.

This file contains the part common to all models (the hidden coefficients enter only through
the reply maps `loc`, `far`):

* `bad`, `failed`, `adm`, `ptOf`: the check, the absorbing failed state, admitted rounds and
  the admitted points, as functions of the proposed points;
* `sep`: two admitted points of opposite labels with positive cutoffs are at distance `≥ r`;
* `simStep`: one round of the reconstruction of the replies; it is non-anticipating, so the
  replies are its unique fixed point;
* `fixed_agree`: two reconstructions agree if their rounds agree inductively.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

variable {n q : ℕ}

/-- A candidate: the level, the radius of the checks, the terminal index and the local set. -/
structure Cand (n q : ℕ) where
  lev : Lvl n
  rad : ℝ
  τ : Fin q
  S : Finset (Fin q)

namespace Cand

variable (K : Cand n q)

/-- The label of a round: local for `S ∪ {τ}`. -/
def isLoc (k : Fin q) : Bool := decide (k ∈ K.S ∨ k = K.τ)

/-- The check of round `k` fails: an earlier proposed point of the opposite label is too close. -/
def bad (y : Fin q → Point (dn n)) (k : Fin q) : Prop :=
  ∃ l : Fin q, l < k ∧ K.isLoc l ≠ K.isLoc k ∧
    0 < Ccut K.lev (y k) * Ccut K.lev (y l) ∧ dproj K.lev (y k) (y l) < K.rad

/-- The simulation has failed at or before round `k`. -/
def failed (y : Fin q → Point (dn n)) (k : Fin q) : Prop :=
  ∃ k' : Fin q, k' ≤ k ∧ K.bad y k'

/-- Round `k` is admitted: it is not after the terminal round and the simulation has not failed. -/
def adm (y : Fin q → Point (dn n)) (k : Fin q) : Prop := k ≤ K.τ ∧ ¬ K.failed y k

open Classical in
/-- The point of round `k`: the proposed point if admitted, the origin otherwise. -/
noncomputable def ptOf (y : Fin q → Point (dn n)) (k : Fin q) : Point (dn n) :=
  if K.adm y k then y k else 0

lemma bad_congr {y y' : Fin q → Point (dn n)} {k : Fin q} (h : ∀ l, l ≤ k → y l = y' l) :
    K.bad y k ↔ K.bad y' k := by
  unfold bad
  refine exists_congr fun l => ?_
  constructor
  · rintro ⟨hl, hlab, hc, hd⟩
    rw [h k le_rfl, h l hl.le] at hc hd
    exact ⟨hl, hlab, hc, hd⟩
  · rintro ⟨hl, hlab, hc, hd⟩
    rw [← h k le_rfl, ← h l hl.le] at hc hd
    exact ⟨hl, hlab, hc, hd⟩

lemma failed_congr {y y' : Fin q → Point (dn n)} {k : Fin q} (h : ∀ l, l ≤ k → y l = y' l) :
    K.failed y k ↔ K.failed y' k := by
  unfold failed
  refine exists_congr fun k' => ?_
  constructor
  · rintro ⟨hk, hb⟩
    exact ⟨hk, (K.bad_congr fun l hl => h l (hl.trans hk)).1 hb⟩
  · rintro ⟨hk, hb⟩
    exact ⟨hk, (K.bad_congr fun l hl => h l (hl.trans hk)).2 hb⟩

lemma ptOf_congr {y y' : Fin q → Point (dn n)} {k : Fin q} (h : ∀ l, l ≤ k → y l = y' l) :
    K.ptOf y k = K.ptOf y' k := by
  classical
  unfold ptOf adm
  rw [K.failed_congr h, h k le_rfl]

lemma failed_mono {y : Fin q → Point (dn n)} {k k' : Fin q} (hkk : k ≤ k') (h : K.failed y k) :
    K.failed y k' := by
  obtain ⟨k0, hk0, hb⟩ := h
  exact ⟨k0, hk0.trans hkk, hb⟩

lemma ptOf_of_adm {y : Fin q → Point (dn n)} {k : Fin q} (h : K.adm y k) : K.ptOf y k = y k := by
  classical
  unfold ptOf
  rw [if_pos h]

lemma ptOf_of_not_adm {y : Fin q → Point (dn n)} {k : Fin q} (h : ¬ K.adm y k) :
    K.ptOf y k = 0 := by
  classical
  unfold ptOf
  rw [if_neg h]

/-- A point with a positive cutoff is admitted. -/
lemma adm_of_Ccut {y : Fin q → Point (dn n)} {k : Fin q} (h : Ccut K.lev (K.ptOf y k) ≠ 0) :
    K.adm y k := by
  by_contra hna
  rw [K.ptOf_of_not_adm hna, Ccut_zero] at h
  exact h rfl

/-- **Separation.** Two points of opposite labels with positive cutoffs are at distance at
least the radius. -/
theorem sep (y : Fin q → Point (dn n)) {k l : Fin q} (hlab : K.isLoc k ≠ K.isLoc l)
    (hpos : 0 < Ccut K.lev (K.ptOf y k) * Ccut K.lev (K.ptOf y l)) :
    K.rad ≤ dproj K.lev (K.ptOf y k) (K.ptOf y l) := by
  have hk : Ccut K.lev (K.ptOf y k) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hl : Ccut K.lev (K.ptOf y l) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hak := K.adm_of_Ccut hk
  have hal := K.adm_of_Ccut hl
  rw [K.ptOf_of_adm hak, K.ptOf_of_adm hal] at hpos ⊢
  by_contra hlt
  have hd : dproj K.lev (y k) (y l) < K.rad := not_le.1 hlt
  have hne : k ≠ l := fun h => hlab (by rw [h])
  rcases lt_or_gt_of_ne hne with hkl | hkl
  · -- `k < l`: the check of round `l`
    apply hal.2
    refine ⟨l, le_rfl, k, hkl, hlab, ?_, ?_⟩
    · rw [mul_comm]
      exact hpos
    · rw [dproj_comm]
      exact hd
  · -- `l < k`: the check of round `k`
    apply hak.2
    exact ⟨k, le_rfl, l, hkl, fun h => hlab h.symm, hpos, hd⟩

/-! ## One round of the reconstruction -/

variable {O : Type} [MeasurableSpace O]

open Classical in
/-- One round of the reconstruction of the replies: before the terminal round and before a
failure, the reply at the proposed point is `loc` at a local round and `far` at a far round;
otherwise it is `(0, 0)`. -/
noncomputable def simStep (A : FieldAlg n O q)
    (loc far : Fin q → Point (dn n) → ℝ × Point (dn n)) (w : O) (r : Replies n q) :
    Replies n q :=
  fun k => if k < K.τ ∧ ¬ K.failed (fun l => A.query l (w, r)) k then
      (if k ∈ K.S then loc k (A.query k (w, r)) else far k (A.query k (w, r)))
    else 0

lemma nonAnt_simStep (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) : NonAnt (K.simStep A loc far w) := by
  classical
  intro k r r' h
  have hq : ∀ l, l ≤ k → A.query l (w, r) = A.query l (w, r') := fun l hl =>
    A.query_nonanticipating l w r r' fun s hs => h s (lt_of_lt_of_le hs hl)
  unfold simStep
  rw [K.failed_congr (y := fun l => A.query l (w, r)) (y' := fun l => A.query l (w, r')) hq,
    hq k le_rfl]

lemma simStep_of_ge (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) (r : Replies n q) {k : Fin q} (hk : ¬ k < K.τ) : K.simStep A loc far w r k = 0 := by
  classical
  unfold simStep
  rw [if_neg fun h => hk h.1]

lemma simStep_of_failed (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) (r : Replies n q) {k : Fin q} (hf : K.failed (fun l => A.query l (w, r)) k) :
    K.simStep A loc far w r k = 0 := by
  classical
  unfold simStep
  rw [if_neg fun h => h.2 hf]

lemma simStep_of_loc (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) (r : Replies n q) {k : Fin q} (hk : k < K.τ)
    (hf : ¬ K.failed (fun l => A.query l (w, r)) k) (hS : k ∈ K.S) :
    K.simStep A loc far w r k = loc k (A.query k (w, r)) := by
  classical
  unfold simStep
  rw [if_pos ⟨hk, hf⟩, if_pos hS]

lemma simStep_of_far (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) (r : Replies n q) {k : Fin q} (hk : k < K.τ)
    (hf : ¬ K.failed (fun l => A.query l (w, r)) k) (hS : k ∉ K.S) :
    K.simStep A loc far w r k = far k (A.query k (w, r)) := by
  classical
  unfold simStep
  rw [if_pos ⟨hk, hf⟩, if_neg hS]

/-- The reconstructed replies. -/
noncomputable def simReplies (A : FieldAlg n O q)
    (loc far : Fin q → Point (dn n) → ℝ × Point (dn n)) (w : O) : Replies n q :=
  (K.simStep A loc far w)^[q] 0

lemma simReplies_fixed (A : FieldAlg n O q) (loc far : Fin q → Point (dn n) → ℝ × Point (dn n))
    (w : O) : K.simStep A loc far w (K.simReplies A loc far w) = K.simReplies A loc far w :=
  iterate_fixed (K.nonAnt_simStep A loc far w) 0

/-! ## Dependence on the reply maps before a round -/

/-- The reconstructed replies before round `k` use the reply maps of the rounds before `k`
only. -/
lemma simReplies_agree (A : FieldAlg n O q)
    {loc far loc' far' : Fin q → Point (dn n) → ℝ × Point (dn n)} (w : O) (k : Fin q)
    (h : ∀ l, l < k → ∀ y, loc l y = loc' l y ∧ far l y = far' l y) :
    ∀ l, l < k → K.simReplies A loc far w l = K.simReplies A loc' far' w l := by
  classical
  have key : ∀ (m : ℕ) (l : Fin q), (l : ℕ) = m → l < k →
      K.simReplies A loc far w l = K.simReplies A loc' far' w l := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hlm hlk
      have hbelow : ∀ s, s < l → K.simReplies A loc far w s = K.simReplies A loc' far' w s :=
        fun s hs => ih (s : ℕ) (by
          have h2 : (s : ℕ) < (l : ℕ) := hs
          omega) s rfl (lt_trans hs hlk)
      have hq : ∀ s, s ≤ l → A.query s (w, K.simReplies A loc far w) =
          A.query s (w, K.simReplies A loc' far' w) := fun s hs =>
        A.query_nonanticipating s w _ _ fun a ha => hbelow a (lt_of_lt_of_le ha hs)
      rw [← congrFun (K.simReplies_fixed A loc far w) l,
        ← congrFun (K.simReplies_fixed A loc' far' w) l]
      unfold simStep
      rw [K.failed_congr (y := fun s => A.query s (w, K.simReplies A loc far w))
        (y' := fun s => A.query s (w, K.simReplies A loc' far' w)) hq, hq l le_rfl,
        (h l hlk _).1, (h l hlk _).2]
  intro l hl
  exact key (l : ℕ) l rfl hl

/-! ## Measurability -/

section Meas

variable {Par : Type*} [MeasurableSpace Par]

lemma measurableSet_failed (y : Par → Fin q → Point (dn n))
    (hy : ∀ l, Measurable fun p => y p l) (k : Fin q) :
    MeasurableSet {p : Par | K.failed (y p) k} := by
  have hC : Measurable (Ccut (n := n) K.lev) := (contDiff_Ccut K.lev).continuous.measurable
  have hpsi := measurable_psi (n := n) K.lev
  have hd : ∀ a b : Fin q, Measurable fun p : Par => dproj K.lev (y p a) (y p b) := by
    intro a b
    unfold dproj
    exact ((hpsi.comp (hy a)).sub (hpsi.comp (hy b))).norm.min
      ((hpsi.comp (hy a)).add (hpsi.comp (hy b))).norm
  have e : {p : Par | K.failed (y p) k} =
      Set.iUnion fun k' : Fin q => Set.iUnion fun l : Fin q =>
        {p : Par | k' ≤ k ∧ l < k' ∧ K.isLoc l ≠ K.isLoc k' ∧
          0 < Ccut K.lev (y p k') * Ccut K.lev (y p l) ∧ dproj K.lev (y p k') (y p l) < K.rad} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k', hk, l, hl, hlab, hc, hdd⟩
      exact ⟨k', l, hk, hl, hlab, hc, hdd⟩
    · rintro ⟨k', l, hk, hl, hlab, hc, hdd⟩
      exact ⟨k', hk, l, hl, hlab, hc, hdd⟩
  rw [e]
  refine MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun l => ?_
  by_cases hcond : k' ≤ k ∧ l < k' ∧ K.isLoc l ≠ K.isLoc k'
  · have e2 : {p : Par | k' ≤ k ∧ l < k' ∧ K.isLoc l ≠ K.isLoc k' ∧
        0 < Ccut K.lev (y p k') * Ccut K.lev (y p l) ∧ dproj K.lev (y p k') (y p l) < K.rad} =
        {p : Par | 0 < Ccut K.lev (y p k') * Ccut K.lev (y p l)} ∩
          {p : Par | dproj K.lev (y p k') (y p l) < K.rad} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨hcond.1, hcond.2.1, hcond.2.2, h.1, h.2⟩⟩
    rw [e2]
    exact (measurableSet_lt measurable_const
      ((hC.comp (hy k')).mul (hC.comp (hy l)))).inter
      (measurableSet_lt (hd k' l) measurable_const)
  · have e2 : {p : Par | k' ≤ k ∧ l < k' ∧ K.isLoc l ≠ K.isLoc k' ∧
        0 < Ccut K.lev (y p k') * Ccut K.lev (y p l) ∧ dproj K.lev (y p k') (y p l) < K.rad} =
        ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
    rw [e2]
    exact MeasurableSet.empty

lemma measurable_ptOf (y : Par → Fin q → Point (dn n)) (hy : ∀ l, Measurable fun p => y p l)
    (k : Fin q) : Measurable fun p : Par => K.ptOf (y p) k := by
  classical
  by_cases hk : k ≤ K.τ
  · have hset := K.measurableSet_failed y hy k
    have e : (fun p : Par => K.ptOf (y p) k) = fun p =>
        if p ∈ {p : Par | K.failed (y p) k} then (0 : Point (dn n)) else y p k := by
      funext p
      by_cases hf : K.failed (y p) k
      · rw [if_pos (show p ∈ {p : Par | K.failed (y p) k} from hf)]
        exact K.ptOf_of_not_adm fun h => h.2 hf
      · rw [if_neg (show p ∉ {p : Par | K.failed (y p) k} from hf)]
        exact K.ptOf_of_adm ⟨hk, hf⟩
    rw [e]
    exact Measurable.ite hset measurable_const (hy k)
  · have e : (fun p : Par => K.ptOf (y p) k) = fun _ => 0 :=
      funext fun p => K.ptOf_of_not_adm fun h => hk h.1
    rw [e]
    exact measurable_const

/-- The reconstructed replies are a Borel function of the parameters when the seed and the
reply maps are. -/
theorem measurable_simReplies (A : FieldAlg n O q) (w : Par → O) (hw : Measurable w)
    (loc far : Par → Fin q → Point (dn n) → ℝ × Point (dn n))
    (hloc : ∀ k, Measurable fun z : Par × Point (dn n) => loc z.1 k z.2)
    (hfar : ∀ k, Measurable fun z : Par × Point (dn n) => far z.1 k z.2) :
    Measurable fun p : Par => K.simReplies A (loc p) (far p) (w p) := by
  classical
  have hstep : ∀ g : Par → Replies n q, Measurable g →
      Measurable fun p : Par => K.simStep A (loc p) (far p) (w p) (g p) := by
    intro g hg
    have hy : ∀ l : Fin q, Measurable fun p : Par => A.query l (w p, g p) := fun l =>
      (A.query_measurable l).comp (hw.prodMk hg)
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k < K.τ
    · have hset := K.measurableSet_failed (fun p l => A.query l (w p, g p)) hy k
      have hl : Measurable fun p : Par => loc p k (A.query k (w p, g p)) := by
        have h := (hloc k).comp (measurable_id.prodMk (hy k))
        exact h
      have hf : Measurable fun p : Par => far p k (A.query k (w p, g p)) := by
        have h := (hfar k).comp (measurable_id.prodMk (hy k))
        exact h
      by_cases hS : k ∈ K.S
      · have e : (fun p : Par => K.simStep A (loc p) (far p) (w p) (g p) k) = fun p =>
            if p ∈ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} then
              (0 : ℝ × Point (dn n)) else loc p k (A.query k (w p, g p)) := by
          funext p
          by_cases hfl : K.failed (fun l => A.query l (w p, g p)) k
          · rw [if_pos (show p ∈ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} from hfl)]
            exact K.simStep_of_failed A _ _ _ _ hfl
          · rw [if_neg (show p ∉ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} from hfl)]
            exact K.simStep_of_loc A _ _ _ _ hk hfl hS
        rw [e]
        exact Measurable.ite hset measurable_const hl
      · have e : (fun p : Par => K.simStep A (loc p) (far p) (w p) (g p) k) = fun p =>
            if p ∈ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} then
              (0 : ℝ × Point (dn n)) else far p k (A.query k (w p, g p)) := by
          funext p
          by_cases hfl : K.failed (fun l => A.query l (w p, g p)) k
          · rw [if_pos (show p ∈ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} from hfl)]
            exact K.simStep_of_failed A _ _ _ _ hfl
          · rw [if_neg (show p ∉ {p : Par | K.failed (fun l => A.query l (w p, g p)) k} from hfl)]
            exact K.simStep_of_far A _ _ _ _ hk hfl hS
        rw [e]
        exact Measurable.ite hset measurable_const hf
    · have e : (fun p : Par => K.simStep A (loc p) (far p) (w p) (g p) k) = fun _ => 0 :=
        funext fun p => K.simStep_of_ge A _ _ _ _ hk
      rw [e]
      exact measurable_const
  have hiter : ∀ m : ℕ, Measurable fun p : Par => (K.simStep A (loc p) (far p) (w p))^[m] 0 := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      have e : (fun p : Par => (K.simStep A (loc p) (far p) (w p))^[m + 1] 0) = fun p =>
          K.simStep A (loc p) (far p) (w p) ((K.simStep A (loc p) (far p) (w p))^[m] 0) :=
        funext fun p => Function.iterate_succ_apply' _ _ _
      rw [e]
      exact hstep _ ih
  exact hiter q

end Meas

end Cand

/-- Two fixed points agree if the two maps agree inductively along the rounds. -/
theorem fixed_agree {α : Type*} {G G' : (Fin q → α) → Fin q → α} {r r' : Fin q → α}
    (hr : G r = r) (hr' : G' r' = r')
    (h : ∀ k : Fin q, (∀ l, l < k → r l = r' l) → G r k = G' r' k) : r = r' := by
  have key : ∀ (m : ℕ) (k : Fin q), (k : ℕ) = m → r k = r' k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      have h1 := h k fun l hl => ih (l : ℕ) (by
        have h2 : (l : ℕ) < (k : ℕ) := hl
        omega) l rfl
      rw [← congrFun hr k, ← congrFun hr' k]
      exact h1
  funext k
  exact key (k : ℕ) k rfl

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Gate.Struct ====================

section

/-!
# Gates and prefix potentials as functions of the field values

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.3 and the proof of Lemma 5.11 (p. 46): the values and
gradients of `V_{i−1}` and `A_i` at a point `x` are determined by the measurements of the
coefficients along `Φ_{j,p}(x)` and its derivatives, `j < i`.

The gates, the gate products and the prefix potentials are written as smooth functions
`gateS`, `gateProdS`, `VpreS` of `(e, x)`, where `e = (H_{l,p}(x))_{l,p}` are the field values
(`fvals`). The gradient in `x` then follows from one application of the chain rule
(`fderiv_Vpre_struct`): it is a function of `x`, the field values and the field gradients.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Prop42

variable {n : ℕ}

/-- Field values `(H_{l,p}(x))_{l,p}`. -/
abbrev FVal (n : ℕ) := Lvl n × Deg n → ℝ

/-- The field values of `Ξ` at `x`. -/
noncomputable def fvals (Ξ : Coef n) (x : Point (dn n)) : FVal n :=
  fun lp => fieldp Ξ lp.1 lp.2 x

/-- The gate of level `l` as a function of the field values and the point. -/
noncomputable def gateS (c : Consts) (l : Lvl n) (z : FVal n × Point (dn n)) : ℝ :=
  (∏ j ∈ Finset.univ.filter (fun j : Lvl n => l ≤ j), Jcut (‖blk z.2 j‖ / Real.sqrt n)) *
    gCut ((1 / tau n) * Real.log (∑ p : Deg n,
      2 * Real.cosh (tau n / (epsG * beta c n l) *
        (z.1 (l, p) / ((n : ℝ) * aa n l p ^ 2) + beta c n l))))

/-- The gate product as a function of the field values and the point. -/
noncomputable def gateProdS (c : Consts) (i : Lvl n) (z : FVal n × Point (dn n)) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Lvl n => j < i), gateS c j z

/-- The prefix potential as a function of the field values and the point. -/
noncomputable def VpreS (c : Consts) (k : ℕ) (z : FVal n × Point (dn n)) : ℝ :=
  Bq z.2 + ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < k),
    gateProdS c j z * Ucut c n j (∑ p : Deg n, z.1 (j, p))

lemma gate_eq_gateS (c : Consts) (Ξ : Coef n) (l : Lvl n) (x : Point (dn n)) :
    gate c Ξ l x = gateS c l (fvals Ξ x, x) := rfl

lemma gateProd_eq_gateProdS (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gateProd c Ξ i x = gateProdS c i (fvals Ξ x, x) := rfl

lemma Vpre_eq_VpreS (c : Consts) (Ξ : Coef n) (k : ℕ) (x : Point (dn n)) :
    Vpre c Ξ k x = VpreS c k (fvals Ξ x, x) := by
  unfold Vpre VpreS
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gateProd_eq_gateProdS, field_eq_sum]
  rfl

/-! ## Smoothness -/

lemma contDiff_eval (lp : Lvl n × Deg n) :
    ContDiff ℝ ∞ fun z : FVal n × Point (dn n) => z.1 lp :=
  (contDiff_apply ℝ ℝ lp).comp contDiff_fst

lemma coshSumS_pos (c : Consts) (l : Lvl n) (z : FVal n × Point (dn n)) :
    0 < ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n l) *
      (z.1 (l, p) / ((n : ℝ) * aa n l p ^ 2) + beta c n l)) := by
  have hne : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩
  exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty

theorem contDiff_gateS (c : Consts) (l : Lvl n) : ContDiff ℝ ∞ (gateS (n := n) c l) := by
  have hJ : ∀ j : Lvl n, ContDiff ℝ ∞ fun z : FVal n × Point (dn n) =>
      Jcut (‖blk z.2 j‖ / Real.sqrt n) := fun j =>
    (contDiff_radial contDiff_Jcut (r0 := 0.725) (by norm_num)
      (fun r hr => Jcut_of_le hr) j).comp contDiff_snd
  have hsum : ContDiff ℝ ∞ fun z : FVal n × Point (dn n) => ∑ p : Deg n,
      2 * Real.cosh (tau n / (epsG * beta c n l) *
        (z.1 (l, p) / ((n : ℝ) * aa n l p ^ 2) + beta c n l)) :=
    ContDiff.sum fun p _ => contDiff_const.mul
      ((contDiff_const.mul (((contDiff_eval (l, p)).div_const _).add contDiff_const)).cosh)
  have hlog := hsum.log fun z => (coshSumS_pos c l z).ne'
  exact (contDiff_prod fun j _ => hJ j).mul (contDiff_gCut.comp (contDiff_const.mul hlog))

theorem contDiff_gateProdS (c : Consts) (i : Lvl n) : ContDiff ℝ ∞ (gateProdS (n := n) c i) :=
  contDiff_prod fun j _ => contDiff_gateS c j

theorem contDiff_VpreS (c : Consts) (k : ℕ) : ContDiff ℝ ∞ (VpreS (n := n) c k) := by
  have hB : ContDiff ℝ ∞ fun z : FVal n × Point (dn n) => Bq z.2 := by
    have h : (fun z : FVal n × Point (dn n) => Bq z.2) = fun z => 3 / 4 * ‖z.2‖ ^ 2 := rfl
    rw [h]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact hB.add (ContDiff.sum fun j _ => (contDiff_gateProdS c j).mul
    ((contDiff_Ucut c n j).comp (ContDiff.sum fun p _ => contDiff_eval (j, p))))

/-! ## The chain rule -/

lemma differentiable_fieldp (Ξ : Coef n) (l : Lvl n) (p : Deg n) :
    Differentiable ℝ (fieldp Ξ l p) := by
  have h := (contDiff_fieldp_joint (n := n) l p).comp (contDiff_prodMk_right Ξ)
  exact h.differentiable (by simp)

/-- The derivative of the field values. -/
lemma hasFDerivAt_fvals (Ξ : Coef n) (x : Point (dn n)) :
    HasFDerivAt (fvals Ξ)
      (ContinuousLinearMap.pi fun lp : Lvl n × Deg n => fderiv ℝ (fieldp Ξ lp.1 lp.2) x) x :=
  hasFDerivAt_pi.2 fun lp => (differentiable_fieldp Ξ lp.1 lp.2 x).hasFDerivAt

/-- **The derivative of a prefix potential through the field values.** -/
theorem fderiv_Vpre_struct (c : Consts) (Ξ : Coef n) (k : ℕ) (x v : Point (dn n)) :
    fderiv ℝ (Vpre c Ξ k) x v =
      fderiv ℝ (VpreS c k) (fvals Ξ x, x)
        ((fun lp : Lvl n × Deg n => fderiv ℝ (fieldp Ξ lp.1 lp.2) x v), v) := by
  have hS : DifferentiableAt ℝ (VpreS (n := n) c k) (fvals Ξ x, x) :=
    (contDiff_VpreS c k).differentiable (by simp) _
  have hpair : HasFDerivAt (fun y : Point (dn n) => (fvals Ξ y, y))
      ((ContinuousLinearMap.pi fun lp : Lvl n × Deg n =>
        fderiv ℝ (fieldp Ξ lp.1 lp.2) x).prod (ContinuousLinearMap.id ℝ (Point (dn n)))) x :=
    (hasFDerivAt_fvals Ξ x).prodMk (hasFDerivAt_id x)
  have hS' : HasFDerivAt (VpreS (n := n) c k) (fderiv ℝ (VpreS c k) (fvals Ξ x, x))
      ((fun y : Point (dn n) => (fvals Ξ y, y)) x) := hS.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun y : Point (dn n) => (fvals Ξ y, y)) x hS' hpair
  have hfun : Vpre c Ξ k = (VpreS c k) ∘ fun y : Point (dn n) => (fvals Ξ y, y) :=
    funext fun y => Vpre_eq_VpreS c Ξ k y
  rw [hfun, hcomp.fderiv]
  rfl

/-- The same for the gate products. -/
theorem fderiv_gateProd_struct (c : Consts) (Ξ : Coef n) (i : Lvl n) (x v : Point (dn n)) :
    fderiv ℝ (gateProd c Ξ i) x v =
      fderiv ℝ (gateProdS c i) (fvals Ξ x, x)
        ((fun lp : Lvl n × Deg n => fderiv ℝ (fieldp Ξ lp.1 lp.2) x v), v) := by
  have hS : DifferentiableAt ℝ (gateProdS (n := n) c i) (fvals Ξ x, x) :=
    (contDiff_gateProdS c i).differentiable (by simp) _
  have hpair : HasFDerivAt (fun y : Point (dn n) => (fvals Ξ y, y))
      ((ContinuousLinearMap.pi fun lp : Lvl n × Deg n =>
        fderiv ℝ (fieldp Ξ lp.1 lp.2) x).prod (ContinuousLinearMap.id ℝ (Point (dn n)))) x :=
    (hasFDerivAt_fvals Ξ x).prodMk (hasFDerivAt_id x)
  have hS' : HasFDerivAt (gateProdS (n := n) c i) (fderiv ℝ (gateProdS c i) (fvals Ξ x, x))
      ((fun y : Point (dn n) => (fvals Ξ y, y)) x) := hS.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun y : Point (dn n) => (fvals Ξ y, y)) x hS' hpair
  have hfun : gateProd c Ξ i = (gateProdS c i) ∘ fun y : Point (dn n) => (fvals Ξ y, y) :=
    funext fun y => gateProd_eq_gateProdS c Ξ i y
  rw [hfun, hcomp.fderiv]
  rfl

/-! ## The reply as a function of the field values and the field gradients -/

/-- Field gradients `(grad H_{l,p}(x))_{l,p}`. -/
abbrev FGrad (n : ℕ) := Lvl n × Deg n → Point (dn n)

/-- The field gradients of `Ξ` at `x`. -/
noncomputable def fgrads (Ξ : Coef n) (x : Point (dn n)) : FGrad n :=
  fun lp => gradient (fieldp Ξ lp.1 lp.2) x

/-- The gradient of the prefix potential from the point, the field values and the field
gradients. -/
noncomputable def gradS (c : Consts) (k : ℕ) (z : Point (dn n) × FVal n × FGrad n) :
    Point (dn n) :=
  WithLp.toLp 2 fun a : Fin (dn n) =>
    fderiv ℝ (VpreS c k) (z.2.1, z.1)
      ((fun lp : Lvl n × Deg n => z.2.2 lp a), EuclideanSpace.single a (1 : ℝ))

/-- The first-order reply of the prefix potential from the point, the field values and the
field gradients. -/
noncomputable def replyS (c : Consts) (k : ℕ) (z : Point (dn n) × FVal n × FGrad n) :
    ℝ × Point (dn n) :=
  (VpreS c k (z.2.1, z.1), gradS c k z)

lemma coord_eq_inner_single (w : Point (dn n)) (a : Fin (dn n)) :
    w a = ⟪w, EuclideanSpace.single a (1 : ℝ)⟫ := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- **The reply is determined by the field values and the field gradients.** -/
theorem replyS_spec (c : Consts) (Ξ : Coef n) (k : ℕ) (x : Point (dn n)) :
    replyS c k (x, fvals Ξ x, fgrads Ξ x) = (Vpre c Ξ k x, gradient (Vpre c Ξ k) x) := by
  refine Prod.ext (Vpre_eq_VpreS c Ξ k x).symm ?_
  show gradS c k (x, fvals Ξ x, fgrads Ξ x) = gradient (Vpre c Ξ k) x
  ext a
  rw [coord_eq_inner_single (gradient (Vpre c Ξ k) x) a, inner_gradient_eq,
    fderiv_Vpre_struct c Ξ k x]
  show fderiv ℝ (VpreS c k) (fvals Ξ x, x)
      ((fun lp : Lvl n × Deg n => fgrads Ξ x lp a), EuclideanSpace.single a (1 : ℝ)) = _
  congr 2
  funext lp
  show gradient (fieldp Ξ lp.1 lp.2) x a = _
  rw [coord_eq_inner_single, inner_gradient_eq]

lemma continuous_gradS_coord (c : Consts) (k : ℕ) (a : Fin (dn n)) :
    Continuous fun z : Point (dn n) × FVal n × FGrad n =>
      fderiv ℝ (VpreS c k) (z.2.1, z.1)
        ((fun lp : Lvl n × Deg n => z.2.2 lp a), EuclideanSpace.single a (1 : ℝ)) := by
  have hD : Continuous (fderiv ℝ (VpreS (n := n) c k)) :=
    (contDiff_VpreS c k).continuous_fderiv (by simp)
  have hbase : Continuous fun z : Point (dn n) × FVal n × FGrad n => ((z.2.1, z.1) :
      FVal n × Point (dn n)) := continuous_snd.fst.prodMk continuous_fst
  have hdir : Continuous fun z : Point (dn n) × FVal n × FGrad n =>
      (((fun lp : Lvl n × Deg n => z.2.2 lp a), EuclideanSpace.single a (1 : ℝ)) :
        FVal n × Point (dn n)) := by
    refine Continuous.prodMk (continuous_pi fun lp => ?_) continuous_const
    exact (EuclideanSpace.proj a).continuous.comp ((continuous_apply lp).comp continuous_snd.snd)
  exact (hD.comp hbase).clm_apply hdir

theorem measurable_replyS (c : Consts) (k : ℕ) : Measurable (replyS (n := n) c k) := by
  have h1 : Measurable fun z : Point (dn n) × FVal n × FGrad n => VpreS c k (z.2.1, z.1) :=
    ((contDiff_VpreS c k).continuous.comp
      (continuous_snd.fst.prodMk continuous_fst)).measurable
  have h2 : Measurable (gradS (n := n) c k) := by
    have h := (WithLp.measurable_toLp 2 (Fin (dn n) → ℝ)).comp
      (measurable_pi_iff.2 fun a => (continuous_gradS_coord c k a).measurable)
    exact h
  exact h1.prodMk h2

/-! ## Dependence on the levels below `k` only -/

/-- The field values of the levels below `k`, the others set to zero. -/
noncomputable def lowVals (k : ℕ) : FVal n →L[ℝ] FVal n :=
  ContinuousLinearMap.pi fun lp : Lvl n × Deg n =>
    if (lp.1 : ℕ) < k then ContinuousLinearMap.proj lp else 0

lemma lowVals_apply (k : ℕ) (e : FVal n) (lp : Lvl n × Deg n) :
    lowVals k e lp = if (lp.1 : ℕ) < k then e lp else 0 := by
  unfold lowVals
  by_cases h : (lp.1 : ℕ) < k <;> simp [h]

lemma gateS_low (c : Consts) (k : ℕ) {l : Lvl n} (hl : (l : ℕ) < k) (e : FVal n)
    (x : Point (dn n)) : gateS c l (lowVals k e, x) = gateS c l (e, x) := by
  unfold gateS
  simp only [lowVals_apply, if_pos hl]

lemma gateProdS_low (c : Consts) (k : ℕ) {j : Lvl n} (hj : (j : ℕ) ≤ k) (e : FVal n)
    (x : Point (dn n)) : gateProdS c j (lowVals k e, x) = gateProdS c j (e, x) := by
  unfold gateProdS
  refine Finset.prod_congr rfl fun l hl => ?_
  have hlj : l < j := (Finset.mem_filter.1 hl).2
  have hlk : (l : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 hlj) hj
  exact gateS_low c k hlk e x

/-- The prefix potential `V_{k−1}` uses the field values of the levels below `k` only. -/
theorem VpreS_low (c : Consts) (k : ℕ) (e : FVal n) (x : Point (dn n)) :
    VpreS c k (lowVals k e, x) = VpreS c k (e, x) := by
  unfold VpreS
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : (j : ℕ) < k := (Finset.mem_filter.1 hj).2
  rw [gateProdS_low c k hjk.le e x]
  simp only [lowVals_apply, if_pos hjk]

/-- The derivative of `VpreS` uses the levels below `k` only. -/
theorem fderiv_VpreS_low (c : Consts) (k : ℕ) (e δ : FVal n) (x v : Point (dn n)) :
    fderiv ℝ (VpreS c k) (e, x) (δ, v) =
      fderiv ℝ (VpreS c k) (lowVals k e, x) (lowVals k δ, v) := by
  have hfun : VpreS (n := n) c k = (VpreS c k) ∘
      ((lowVals k).prodMap (ContinuousLinearMap.id ℝ (Point (dn n)))) := by
    funext z
    exact (VpreS_low c k z.1 z.2).symm
  have hS : DifferentiableAt ℝ (VpreS (n := n) c k)
      (((lowVals k).prodMap (ContinuousLinearMap.id ℝ (Point (dn n)))) (e, x)) :=
    (contDiff_VpreS c k).differentiable (by simp) _
  have hcomp := HasFDerivAt.comp (e, x) hS.hasFDerivAt
    ((lowVals k).prodMap (ContinuousLinearMap.id ℝ (Point (dn n)))).hasFDerivAt
  conv_lhs => rw [hfun]
  rw [hcomp.fderiv]
  rfl

/-- **The reply of `V_{k−1}` depends on the field data of the levels below `k` only.** -/
theorem replyS_congr (c : Consts) (k : ℕ) (x : Point (dn n)) {e e' : FVal n} {g g' : FGrad n}
    (he : ∀ lp : Lvl n × Deg n, (lp.1 : ℕ) < k → e lp = e' lp)
    (hg : ∀ lp : Lvl n × Deg n, (lp.1 : ℕ) < k → g lp = g' lp) :
    replyS c k (x, e, g) = replyS c k (x, e', g') := by
  have hlow : lowVals k e = lowVals k e' := by
    funext lp
    rw [lowVals_apply, lowVals_apply]
    by_cases h : (lp.1 : ℕ) < k
    · rw [if_pos h, if_pos h, he lp h]
    · rw [if_neg h, if_neg h]
  refine Prod.ext ?_ ?_
  · show VpreS c k (e, x) = VpreS c k (e', x)
    rw [← VpreS_low c k e x, ← VpreS_low c k e' x, hlow]
  · show gradS c k (x, e, g) = gradS c k (x, e', g')
    unfold gradS
    congr 1
    funext a
    show fderiv ℝ (VpreS c k) (e, x) ((fun lp => g lp a), EuclideanSpace.single a (1 : ℝ)) =
      fderiv ℝ (VpreS c k) (e', x) ((fun lp => g' lp a), EuclideanSpace.single a (1 : ℝ))
    rw [fderiv_VpreS_low c k e, fderiv_VpreS_low c k e', hlow]
    congr 2
    funext lp
    rw [lowVals_apply, lowVals_apply]
    by_cases h : (lp.1 : ℕ) < k
    · rw [if_pos h, if_pos h, hg lp h]
    · rw [if_neg h, if_neg h]

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Rec.Meas ====================

section

/-!
# Measurements at a point

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.3 and the proof of Lemma 5.11 (p. 46): at an admitted
point `x`, the candidate simulation records the measurements of the coefficients along
`Φ_{l,p}(x)` and `D_{e_a} Φ_{l,p}(x)` for `l < i`, `p ∈ P`, `1 ≤ a ≤ d_n`; these determine the
value and the gradient of `V_{i−1}` at `x`.

* `mvec i x κ` is the measurement vector with index `κ = ((l, p), value | coordinate a)`; it is
  `0` for `l ≥ i`.
* `measOf i Ξ x` is the batch of measurements of `Ξ`; its entries are the field values and the
  coordinates of the field gradients of the levels below `i` (`valsOf`, `gradsOf`).
* `reply_of_meas`: the reply of `V_{i−1}` is `replyS` applied to the data read from the batch.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate SampQueryLB.Dev.Prop42

variable {n : ℕ}

/-- Index of a scalar measurement at a point: a pair `(l, p)` and either the value (`none`) or
a coordinate direction (`some a`). -/
abbrev MIdx (n : ℕ) := (Lvl n × Deg n) × Option (Fin (dn n))

/-- The measurement vector with index `κ` at the point `x`, for the levels below `i`. -/
noncomputable def mvec (i : Lvl n) (x : Point (dn n)) (κ : MIdx n) : Coef n :=
  if κ.1.1 < i then
    (match κ.2 with
      | none => feat κ.1.1 κ.1.2 x
      | some a => fderiv ℝ (feat κ.1.1 κ.1.2) x (EuclideanSpace.single a (1 : ℝ)))
  else 0

lemma mvec_none {i l : Lvl n} (hl : l < i) (p : Deg n) (x : Point (dn n)) :
    mvec i x ((l, p), none) = feat l p x := by
  unfold mvec
  rw [if_pos hl]

lemma mvec_some {i l : Lvl n} (hl : l < i) (p : Deg n) (x : Point (dn n)) (a : Fin (dn n)) :
    mvec i x ((l, p), some a) = fderiv ℝ (feat l p) x (EuclideanSpace.single a (1 : ℝ)) := by
  unfold mvec
  rw [if_pos hl]

lemma mvec_high {i : Lvl n} {κ : MIdx n} (h : ¬ κ.1.1 < i) (x : Point (dn n)) :
    mvec i x κ = 0 := by
  unfold mvec
  rw [if_neg h]

/-- Every measurement vector has one of the forms allowed in Corollary 5.6. -/
lemma mvec_form (i : Lvl n) (x : Point (dn n)) (κ : MIdx n) :
    mvec i x κ = 0 ∨ ∃ (j : Lvl n) (p : Deg n), j < i ∧
      (mvec i x κ = feat j p x ∨ ∃ v : Point (dn n), mvec i x κ = fderiv ℝ (feat j p) x v) := by
  obtain ⟨⟨l, p⟩, o⟩ := κ
  by_cases hl : l < i
  · right
    refine ⟨l, p, hl, ?_⟩
    cases o with
    | none => exact Or.inl (mvec_none hl p x)
    | some a => exact Or.inr ⟨_, mvec_some hl p x a⟩
  · exact Or.inl (mvec_high hl x)

lemma continuous_mvec (i : Lvl n) (κ : MIdx n) : Continuous fun x : Point (dn n) => mvec i x κ := by
  obtain ⟨⟨l, p⟩, o⟩ := κ
  by_cases hl : l < i
  · cases o with
    | none =>
      have e : (fun x : Point (dn n) => mvec i x ((l, p), none)) = feat l p :=
        funext fun x => mvec_none hl p x
      rw [e]
      exact (contDiff_feat l p).continuous
    | some a =>
      have e : (fun x : Point (dn n) => mvec i x ((l, p), some a)) =
          fun x => fderiv ℝ (feat l p) x (EuclideanSpace.single a (1 : ℝ)) :=
        funext fun x => mvec_some hl p x a
      rw [e]
      exact ((contDiff_feat l p).continuous_fderiv (by simp)).clm_apply continuous_const
  · have e : (fun x : Point (dn n) => mvec i x ((l, p), o)) = fun _ => 0 :=
      funext fun x => mvec_high hl x
    rw [e]
    exact continuous_const

/-- The derivative of a field in a direction. -/
lemma fderiv_fieldp (Ξ : Coef n) (l : Lvl n) (p : Deg n) (x v : Point (dn n)) :
    fderiv ℝ (fieldp Ξ l p) x v = ⟪Ξ, fderiv ℝ (feat l p) x v⟫ := by
  have hΦ : HasFDerivAt (feat l p) (fderiv ℝ (feat l p) x) x :=
    (differentiable_feat l p x).hasFDerivAt
  have hf : HasFDerivAt (fieldp Ξ l p) ((innerSL ℝ Ξ).comp (fderiv ℝ (feat l p) x)) x :=
    (innerSL ℝ Ξ).hasFDerivAt.comp x hΦ
  rw [hf.fderiv]
  rfl

/-- The batch of measurements of `Ξ` at `x`. -/
noncomputable def measOf (i : Lvl n) (Ξ : Coef n) (x : Point (dn n)) : MIdx n → ℝ :=
  fun κ => ⟪Ξ, mvec i x κ⟫

/-- The field values read from a batch. -/
def valsOf (z : MIdx n → ℝ) : FVal n := fun lp => z (lp, none)

/-- The field gradients read from a batch. -/
noncomputable def gradsOf (z : MIdx n → ℝ) : FGrad n :=
  fun lp => WithLp.toLp 2 fun a : Fin (dn n) => z (lp, some a)

lemma valsOf_measOf {i : Lvl n} (Ξ : Coef n) (x : Point (dn n)) {lp : Lvl n × Deg n}
    (h : lp.1 < i) : valsOf (measOf i Ξ x) lp = fvals Ξ x lp := by
  obtain ⟨l, p⟩ := lp
  show ⟪Ξ, mvec i x ((l, p), none)⟫ = fieldp Ξ l p x
  rw [mvec_none h]
  rfl

lemma gradsOf_measOf {i : Lvl n} (Ξ : Coef n) (x : Point (dn n)) {lp : Lvl n × Deg n}
    (h : lp.1 < i) : gradsOf (measOf i Ξ x) lp = fgrads Ξ x lp := by
  obtain ⟨l, p⟩ := lp
  ext a
  show ⟪Ξ, mvec i x ((l, p), some a)⟫ = gradient (fieldp Ξ l p) x a
  rw [mvec_some h, coord_eq_inner_single (gradient (fieldp Ξ l p) x) a, inner_gradient_eq,
    fderiv_fieldp]

/-- **The reply of `V_{i−1}` from the batch of measurements at the point.** -/
theorem reply_of_meas (c : Consts) (i : Lvl n) (Ξ : Coef n) (x : Point (dn n)) :
    replyS c i (x, valsOf (measOf i Ξ x), gradsOf (measOf i Ξ x)) =
      (Vpre c Ξ i x, gradient (Vpre c Ξ i) x) := by
  rw [← replyS_spec c Ξ i x]
  exact replyS_congr c i x (fun lp h => valsOf_measOf Ξ x (Fin.lt_def.2 h))
    (fun lp h => gradsOf_measOf Ξ x (Fin.lt_def.2 h))

lemma measurable_valsOf : Measurable (valsOf (n := n)) :=
  measurable_pi_iff.2 fun lp => measurable_pi_apply (lp, none)

lemma measurable_gradsOf : Measurable (gradsOf (n := n)) := by
  refine measurable_pi_iff.2 fun lp => ?_
  have h := (WithLp.measurable_toLp 2 (Fin (dn n) → ℝ)).comp
    (measurable_pi_iff.2 fun a : Fin (dn n) =>
      (measurable_pi_apply ((lp, some a) : MIdx n) : Measurable fun z : MIdx n → ℝ => z (lp, some a)))
  exact h

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Process ====================

section

/-!
# The candidate simulation as a measurement process

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 5.11 (pp. 46-47) with the mean correction of
Section 7.4. For a candidate `(tau, S)` at level `i`, the simulation is an adaptive measurement
process on the seed `(omega, Xi_s)`, `Xi_s` a copy of the coefficients used for the levels `>= i`:

* at each round it measures the coefficients along `Phi_{l,p}(x)` and `D_{e_a} Phi_{l,p}(x)`,
  `l < i`, at the point `x` of the round (`proc`);
* from the batch of a local round it computes the reply of `V_{i-1}`, from the batch of a far
  round and `Xi_s` the reply of `V_i` (`repR`, `repR_spec`).

The record of the process is identified in closed form (`record_eq`): its points are those of
the reconstruction with the true reply maps of the model (`mPt`). Hence

* in the shared model the terminal point is the `tau`-th query of the run of the algorithm on
  `V_i`, provided the points of `S` are inactive and no check fails (`mPt_shared`);
* in the independent model the terminal point is the output of an algorithm querying `V_{i-1}`
  at the rounds of `S` only (`subAlg`, `subAlg_output`).

The terminal event is read from the transcript (`termSet`, `mem_termSet_mRec`).
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate SampQueryLB.Dev.Prop42

variable {n q : ℕ}

/-! ## Field data from a batch -/

/-- The measurement vectors of all levels. -/
noncomputable def mvecA (x : Point (dn n)) (κ : MIdx n) : Coef n :=
  match κ.2 with
  | none => feat κ.1.1 κ.1.2 x
  | some a => fderiv ℝ (feat κ.1.1 κ.1.2) x (EuclideanSpace.single a (1 : ℝ))

lemma mvec_eq_mvecA {i : Lvl n} {κ : MIdx n} (h : κ.1.1 < i) (x : Point (dn n)) :
    mvec i x κ = mvecA x κ := by
  obtain ⟨⟨l, p⟩, o⟩ := κ
  cases o with
  | none => exact mvec_none h p x
  | some a => exact mvec_some h p x a

lemma continuous_mvecA (κ : MIdx n) : Continuous fun x : Point (dn n) => mvecA x κ := by
  obtain ⟨⟨l, p⟩, o⟩ := κ
  cases o with
  | none =>
    show Continuous fun x : Point (dn n) => feat l p x
    exact (contDiff_feat l p).continuous
  | some a =>
    show Continuous fun x : Point (dn n) =>
      fderiv ℝ (feat l p) x (EuclideanSpace.single a (1 : ℝ))
    exact ((contDiff_feat l p).continuous_fderiv (by simp)).clm_apply continuous_const

/-- A measurement along `mvecA y κ` uses the coefficients of the block of `κ` only. -/
lemma inner_mvecA_congr {Ξ Ξ' : Coef n} (y : Point (dn n)) (κ : MIdx n)
    (h : ∀ k : CIdx n, k.1.1 = κ.1.1 → Ξ k = Ξ' k) : ⟪Ξ, mvecA y κ⟫ = ⟪Ξ', mvecA y κ⟫ := by
  obtain ⟨⟨l, p⟩, o⟩ := κ
  cases o with
  | none => exact fieldp_congr h p y
  | some a =>
    show ⟪Ξ, fderiv ℝ (feat l p) y (EuclideanSpace.single a (1 : ℝ))⟫ =
      ⟪Ξ', fderiv ℝ (feat l p) y (EuclideanSpace.single a (1 : ℝ))⟫
    rw [← fderiv_fieldp, ← fderiv_fieldp]
    have e : fieldp Ξ l p = fieldp Ξ' l p := funext fun x => fieldp_congr h p x
    rw [e]

lemma gradsOf_mvecA (Ξ : Coef n) (y : Point (dn n)) (lp : Lvl n × Deg n) :
    (WithLp.toLp 2 fun a : Fin (dn n) => ⟪Ξ, mvecA y (lp, some a)⟫) = fgrads Ξ y lp := by
  obtain ⟨l, p⟩ := lp
  ext a
  show ⟪Ξ, fderiv ℝ (feat l p) y (EuclideanSpace.single a (1 : ℝ))⟫ =
    gradient (fieldp Ξ l p) y a
  rw [coord_eq_inner_single (gradient (fieldp Ξ l p) y) a, inner_gradient_eq, fderiv_fieldp]

/-- The field data at a point: for the levels below `i` they are read from a batch, the part of
the mean being removed; for the other levels they are computed from a copy `Ξs` of the
coefficients. -/
noncomputable def dataOf (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξs : Coef n)
    (ζ : MIdx n → ℝ) (y : Point (dn n)) : MIdx n → ℝ :=
  fun κ => if κ.1.1 < i then ζ κ - ⟪shift c x0, mvecA y κ⟫ else ⟪Ξs - shift c x0, mvecA y κ⟫

lemma dataOf_low (c : Consts) (x0 : Point (dn n)) {i : Lvl n} {κ : MIdx n} (h : κ.1.1 < i)
    (Ξs Ξ : Coef n) (y : Point (dn n)) :
    dataOf c x0 i Ξs (measOf i Ξ y) y κ = ⟪Ξ - shift c x0, mvecA y κ⟫ := by
  unfold dataOf measOf
  rw [if_pos h, mvec_eq_mvecA h, inner_sub_left]

lemma dataOf_high (c : Consts) (x0 : Point (dn n)) {i : Lvl n} {κ : MIdx n} (h : ¬ κ.1.1 < i)
    (Ξs : Coef n) (ζ : MIdx n → ℝ) (y : Point (dn n)) :
    dataOf c x0 i Ξs ζ y κ = ⟪Ξs - shift c x0, mvecA y κ⟫ := by
  unfold dataOf
  rw [if_neg h]

/-- The data read from the batch of `Ξ` are the data of the glued coefficients. -/
lemma dataOf_glue (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξs Ξ : Coef n)
    (y : Point (dn n)) (κ : MIdx n) :
    dataOf c x0 i Ξs (measOf i Ξ y) y κ = ⟪glue i (Ξ, Ξs) - shift c x0, mvecA y κ⟫ := by
  by_cases h : κ.1.1 < i
  · rw [dataOf_low c x0 h]
    refine inner_mvecA_congr y κ fun k hk => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, glue_apply_low i (Ξ, Ξs) (by rw [hk]; exact h)]
  · rw [dataOf_high c x0 h]
    refine inner_mvecA_congr y κ fun k hk => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, glue_apply_high i (Ξ, Ξs) (by rw [hk]; exact h)]

lemma measurable_dataOf (c : Consts) (x0 : Point (dn n)) (i : Lvl n) :
    Measurable fun z : Coef n × (MIdx n → ℝ) × Point (dn n) => dataOf c x0 i z.1 z.2.1 z.2.2 := by
  refine measurable_pi_iff.2 fun κ => ?_
  have hm : Continuous fun z : Coef n × (MIdx n → ℝ) × Point (dn n) => mvecA z.2.2 κ :=
    (continuous_mvecA κ).comp continuous_snd.snd
  by_cases h : κ.1.1 < i
  · have e : (fun z : Coef n × (MIdx n → ℝ) × Point (dn n) => dataOf c x0 i z.1 z.2.1 z.2.2 κ) =
        fun z => z.2.1 κ - ⟪shift c x0, mvecA z.2.2 κ⟫ := funext fun z => if_pos h
    rw [e]
    have hc : Continuous fun z : Coef n × (MIdx n → ℝ) × Point (dn n) =>
        ⟪shift c x0, mvecA z.2.2 κ⟫ := continuous_const.inner hm
    exact ((measurable_pi_apply κ).comp measurable_snd.fst).sub hc.measurable
  · have e : (fun z : Coef n × (MIdx n → ℝ) × Point (dn n) => dataOf c x0 i z.1 z.2.1 z.2.2 κ) =
        fun z => ⟪z.1 - shift c x0, mvecA z.2.2 κ⟫ := funext fun z => if_neg h
    rw [e]
    have hc : Continuous fun z : Coef n × (MIdx n → ℝ) × Point (dn n) =>
        ⟪z.1 - shift c x0, mvecA z.2.2 κ⟫ := (continuous_fst.sub continuous_const).inner hm
    exact hc.measurable

/-- The reply of the prefix potential with `m` levels computed from the data at the point. -/
noncomputable def repR (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξs : Coef n) (m : ℕ)
    (ζ : MIdx n → ℝ) (y : Point (dn n)) : ℝ × Point (dn n) :=
  replyS c m (y, valsOf (dataOf c x0 i Ξs ζ y), gradsOf (dataOf c x0 i Ξs ζ y))

/-- **The reply from a batch.** With the batch of `Ξ` at the point, the computed reply is the
reply of the prefix potential of the glued coefficients, with the mean removed. -/
theorem repR_spec (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξs Ξ : Coef n) (m : ℕ)
    (y : Point (dn n)) :
    repR c x0 i Ξs m (measOf i Ξ y) y =
      (Vpre c (glue i (Ξ, Ξs) - shift c x0) m y,
        gradient (Vpre c (glue i (Ξ, Ξs) - shift c x0) m) y) := by
  rw [← replyS_spec c (glue i (Ξ, Ξs) - shift c x0) m y]
  unfold repR
  have hd : dataOf c x0 i Ξs (measOf i Ξ y) y =
      fun κ => ⟪glue i (Ξ, Ξs) - shift c x0, mvecA y κ⟫ :=
    funext fun κ => dataOf_glue c x0 i Ξs Ξ y κ
  rw [hd]
  have hv : valsOf (fun κ : MIdx n => ⟪glue i (Ξ, Ξs) - shift c x0, mvecA y κ⟫) =
      fvals (glue i (Ξ, Ξs) - shift c x0) y := funext fun lp => rfl
  have hg : gradsOf (fun κ : MIdx n => ⟪glue i (Ξ, Ξs) - shift c x0, mvecA y κ⟫) =
      fgrads (glue i (Ξ, Ξs) - shift c x0) y := funext fun lp => gradsOf_mvecA _ y lp
  rw [hv, hg]

lemma Vpre_glue_low (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξ Ξs : Coef n) :
    Vpre c (glue i (Ξ, Ξs) - shift c x0) i = Vpre c (Ξ - shift c x0) i :=
  Vpre_congr c fun k hk => by
    rw [PiLp.sub_apply, PiLp.sub_apply, glue_apply_low i (Ξ, Ξs) (Fin.lt_def.2 hk)]

lemma measurable_repR (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (m : ℕ) :
    Measurable fun z : Coef n × (MIdx n → ℝ) × Point (dn n) => repR c x0 i z.1 m z.2.1 z.2.2 := by
  have hd := measurable_dataOf (n := n) c x0 i
  have h := (measurable_replyS (n := n) c m).comp
    (measurable_snd.snd.prodMk ((measurable_valsOf.comp hd).prodMk (measurable_gradsOf.comp hd)))
  exact h

/-- The gate of level `l` uses the field values of level `l` only. -/
lemma gateS_congr (c : Consts) (l : Lvl n) {e e' : FVal n} (x : Point (dn n))
    (h : ∀ p : Deg n, e (l, p) = e' (l, p)) : gateS c l (e, x) = gateS c l (e', x) := by
  simp only [gateS, h]

/-! ## Records with batches indexed by `MIdx` -/

/-- The number of scalar measurements at a point. -/
noncomputable abbrev MM (n : ℕ) : ℕ := Fintype.card (MIdx n)

/-- The enumeration of the measurement indices. -/
noncomputable def eM (n : ℕ) : MIdx n ≃ Fin (MM n) := Fintype.equivFin (MIdx n)

/-- The batch of round `k` of a record, indexed by `MIdx`. -/
noncomputable def bat (z : Rec q (fun _ => MM n)) (k : Fin q) : MIdx n → ℝ :=
  fun κ => z k (eM n κ)

lemma measurable_bat (k : Fin q) : Measurable fun z : Rec q (fun _ => MM n) => bat z k := by
  refine measurable_pi_iff.2 fun κ => ?_
  have h1 : Measurable fun z : Rec q (fun _ => MM n) => z k := measurable_pi_apply k
  have h2 : Measurable fun v : Fin (MM n) → ℝ => v (eM n κ) := measurable_pi_apply _
  have h := h2.comp h1
  exact h

/-- A reconstruction and a run agree before a round when their rounds agree inductively. -/
theorem fixed_agree_lt {α : Type*} {G G' : (Fin q → α) → Fin q → α} {r r' : Fin q → α}
    (hr : G r = r) (hr' : G' r' = r') (τ : Fin q)
    (h : ∀ k : Fin q, k < τ → (∀ l, l < k → r l = r' l) → G r k = G' r' k) :
    ∀ k, k < τ → r k = r' k := by
  have key : ∀ (m : ℕ) (k : Fin q), (k : ℕ) = m → k < τ → r k = r' k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hkτ
      have h1 := h k hkτ fun l hl => ih (l : ℕ) (by
        have h2 : (l : ℕ) < (k : ℕ) := hl
        omega) l rfl (lt_trans hl hkτ)
      rw [← congrFun hr k, ← congrFun hr' k]
      exact h1
  intro k hk
  exact key (k : ℕ) k rfl hk

namespace Cand

variable (K : Cand n q) {O : Type} [MeasurableSpace O] (A : FieldAlg n O q) (c : Consts)
  (x0 : Point (dn n))

/-! ## The process -/

/-- The replies reconstructed from the seed and the record. -/
noncomputable def pReplies (w : O × Coef n) (z : Rec q (fun _ => MM n)) : Replies n q :=
  K.simReplies A (fun k y => repR c x0 K.lev w.2 (K.lev : ℕ) (bat z k) y)
    (fun k y => repR c x0 K.lev w.2 ((K.lev : ℕ) + 1) (bat z k) y) w.1

/-- The proposed points. -/
noncomputable def pProp (w : O × Coef n) (z : Rec q (fun _ => MM n)) (k : Fin q) :
    Point (dn n) :=
  A.query k (w.1, K.pReplies A c x0 w z)

/-- The points of the simulation. -/
noncomputable def pPt (w : O × Coef n) (z : Rec q (fun _ => MM n)) (k : Fin q) : Point (dn n) :=
  K.ptOf (K.pProp A c x0 w z) k

lemma pReplies_agree (w : O × Coef n) {z z' : Rec q (fun _ => MM n)} (k : Fin q)
    (h : ∀ j, j < k → z j = z' j) :
    ∀ l, l < k → K.pReplies A c x0 w z l = K.pReplies A c x0 w z' l := by
  refine K.simReplies_agree A w.1 k fun l hl y => ?_
  have e : bat z l = bat z' l := by
    unfold bat
    rw [h l hl]
  refine ⟨?_, ?_⟩
  · show repR c x0 K.lev w.2 (K.lev : ℕ) (bat z l) y = repR c x0 K.lev w.2 (K.lev : ℕ) (bat z' l) y
    rw [e]
  · show repR c x0 K.lev w.2 ((K.lev : ℕ) + 1) (bat z l) y =
      repR c x0 K.lev w.2 ((K.lev : ℕ) + 1) (bat z' l) y
    rw [e]

/-- The point of round `k` uses the batches before round `k` only. -/
lemma pPt_agree (w : O × Coef n) {z z' : Rec q (fun _ => MM n)} (k : Fin q)
    (h : ∀ j, j < k → z j = z' j) : K.pPt A c x0 w z k = K.pPt A c x0 w z' k := by
  unfold pPt
  refine K.ptOf_congr fun l hl => ?_
  show A.query l (w.1, K.pReplies A c x0 w z) = A.query l (w.1, K.pReplies A c x0 w z')
  exact A.query_nonanticipating l w.1 _ _ fun s hs =>
    K.pReplies_agree A c x0 w k h s (lt_of_lt_of_le hs hl)

lemma measurable_pReplies :
    Measurable fun p : (O × Coef n) × Rec q (fun _ => MM n) => K.pReplies A c x0 p.1 p.2 := by
  have hrep : ∀ (m : ℕ) (k : Fin q),
      Measurable fun zz : ((O × Coef n) × Rec q (fun _ => MM n)) × Point (dn n) =>
        repR c x0 K.lev zz.1.1.2 m (bat zz.1.2 k) zz.2 := by
    intro m k
    have hg : Measurable fun zz : ((O × Coef n) × Rec q (fun _ => MM n)) × Point (dn n) =>
        ((zz.1.1.2, bat zz.1.2 k, zz.2) : Coef n × (MIdx n → ℝ) × Point (dn n)) :=
      (measurable_fst.fst.snd).prodMk
        (((measurable_bat (n := n) (q := q) k).comp measurable_fst.snd).prodMk measurable_snd)
    have h := (measurable_repR (n := n) c x0 K.lev m).comp hg
    exact h
  exact K.measurable_simReplies A (fun p : (O × Coef n) × Rec q (fun _ => MM n) => p.1.1)
    measurable_fst.fst
    (fun p k y => repR c x0 K.lev p.1.2 (K.lev : ℕ) (bat p.2 k) y)
    (fun p k y => repR c x0 K.lev p.1.2 ((K.lev : ℕ) + 1) (bat p.2 k) y)
    (hrep K.lev) (hrep ((K.lev : ℕ) + 1))

lemma measurable_pProp (k : Fin q) :
    Measurable fun p : (O × Coef n) × Rec q (fun _ => MM n) => K.pProp A c x0 p.1 p.2 k := by
  have h := (A.query_measurable k).comp
    (measurable_fst.fst.prodMk (K.measurable_pReplies A c x0))
  exact h

lemma measurable_pPt (k : Fin q) :
    Measurable fun p : (O × Coef n) × Rec q (fun _ => MM n) => K.pPt A c x0 p.1 p.2 k := by
  have h := K.measurable_ptOf
    (fun (p : (O × Coef n) × Rec q (fun _ => MM n)) l => K.pProp A c x0 p.1 p.2 l)
    (fun l => K.measurable_pProp A c x0 l) k
  exact h

/-- **The candidate simulation** as an adaptive measurement process. -/
noncomputable def proc : MeasProcess (Coef n) (O × Coef n) q (fun _ => MM n) where
  batch := fun k wz b => mvec K.lev (K.pPt A c x0 wz.1 wz.2 k) ((eM n).symm b)
  label := fun k _ => K.isLoc k
  batch_measurable := fun k => by
    refine measurable_pi_iff.2 fun b => ?_
    have h := (continuous_mvec K.lev ((eM n).symm b)).measurable.comp (K.measurable_pPt A c x0 k)
    exact h
  label_measurable := fun _ => measurable_const
  batch_nonanticipating := fun k w z z' h => by
    funext b
    show mvec K.lev (K.pPt A c x0 w z k) ((eM n).symm b) =
      mvec K.lev (K.pPt A c x0 w z' k) ((eM n).symm b)
    rw [K.pPt_agree A c x0 w k h]
  label_nonanticipating := fun _ _ _ _ _ => rfl

/-- The measurement vectors have the form required in Corollary 5.6. -/
lemma proc_batch_form (k : Fin q) (w : O × Coef n) (z : Rec q (fun _ => MM n))
    (b : Fin (MM n)) :
    (K.proc A c x0).batch k (w, z) b = 0 ∨
      ∃ (j : Lvl n) (p : Deg n), j < K.lev ∧
        ((K.proc A c x0).batch k (w, z) b = feat j p (K.pPt A c x0 w z k) ∨
          ∃ v : Point (dn n),
            (K.proc A c x0).batch k (w, z) b = fderiv ℝ (feat j p) (K.pPt A c x0 w z k) v) :=
  mvec_form K.lev _ _

/-- The separation of the points of opposite labels. -/
lemma proc_sep (w : O × Coef n) (z : Rec q (fun _ => MM n)) {k l : Fin q}
    (hk : (K.proc A c x0).label k (w, z) = true) (hl : (K.proc A c x0).label l (w, z) = false)
    (hpos : 0 < Ccut K.lev (K.pPt A c x0 w z k) * Ccut K.lev (K.pPt A c x0 w z l)) :
    K.rad ≤ ‖psi K.lev (K.pPt A c x0 w z k) - psi K.lev (K.pPt A c x0 w z l)‖ ∧
      K.rad ≤ ‖psi K.lev (K.pPt A c x0 w z k) + psi K.lev (K.pPt A c x0 w z l)‖ := by
  have h1 : K.isLoc k = true := hk
  have h2 : K.isLoc l = false := hl
  have hlab : K.isLoc k ≠ K.isLoc l := by
    rw [h1, h2]
    exact Bool.noConfusion
  have h := K.sep (K.pProp A c x0 w z) hlab hpos
  exact le_min_iff.1 h

/-! ## The record in closed form -/

end Cand

/-- The reply of `V_{i−1}` with the coefficients `ξl`. -/
noncomputable def locM (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (ξl : Coef n)
    (y : Point (dn n)) : ℝ × Point (dn n) :=
  (Vpre c (ξl - shift c x0) i y, gradient (Vpre c (ξl - shift c x0) i) y)

/-- The reply of `V_i` with the coefficients `ξf` below level `i` and `Ξs` from level `i`. -/
noncomputable def farM (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (Ξs ξf : Coef n)
    (y : Point (dn n)) : ℝ × Point (dn n) :=
  (Vpre c (glue i (ξf, Ξs) - shift c x0) ((i : ℕ) + 1) y,
    gradient (Vpre c (glue i (ξf, Ξs) - shift c x0) ((i : ℕ) + 1)) y)

namespace Cand

variable (K : Cand n q) {O : Type} [MeasurableSpace O] (A : FieldAlg n O q) (c : Consts)
  (x0 : Point (dn n))

/-- The replies of the reconstruction with the reply maps of the model. -/
noncomputable def mReplies (w : O × Coef n) (ξl ξf : Coef n) : Replies n q :=
  K.simReplies A (fun _ => locM c x0 K.lev ξl) (fun _ => farM c x0 K.lev w.2 ξf) w.1

/-- The proposed points of the model. -/
noncomputable def mProp (w : O × Coef n) (ξl ξf : Coef n) (k : Fin q) : Point (dn n) :=
  A.query k (w.1, K.mReplies A c x0 w ξl ξf)

/-- The points of the model. -/
noncomputable def mPt (w : O × Coef n) (ξl ξf : Coef n) (k : Fin q) : Point (dn n) :=
  K.ptOf (K.mProp A c x0 w ξl ξf) k

/-- The record of the model: the measurements of `ξl` at the local rounds and of `ξf` at the
far rounds, at the points of the model. -/
noncomputable def mRec (w : O × Coef n) (ξl ξf : Coef n) : Rec q (fun _ => MM n) :=
  fun k b => ⟪(if K.isLoc k = true then ξl else ξf),
    mvec K.lev (K.mPt A c x0 w ξl ξf k) ((eM n).symm b)⟫

lemma bat_mRec (w : O × Coef n) (ξl ξf : Coef n) (k : Fin q) :
    bat (K.mRec A c x0 w ξl ξf) k =
      measOf K.lev (if K.isLoc k = true then ξl else ξf) (K.mPt A c x0 w ξl ξf k) := by
  funext κ
  show ⟪(if K.isLoc k = true then ξl else ξf),
      mvec K.lev (K.mPt A c x0 w ξl ξf k) ((eM n).symm (eM n κ))⟫ = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma isLoc_of_mem {k : Fin q} (h : k ∈ K.S) : K.isLoc k = true := by
  unfold isLoc
  exact decide_eq_true (Or.inl h)

lemma isLoc_τ : K.isLoc K.τ = true := by
  unfold isLoc
  exact decide_eq_true (Or.inr rfl)

lemma isLoc_of_not_mem {k : Fin q} (h : k ∉ K.S) (hk : k ≠ K.τ) : K.isLoc k = false := by
  unfold isLoc
  exact decide_eq_false fun h' => h'.elim h hk

/-- The reconstruction from the record of the model gives the replies of the model. -/
theorem pReplies_mRec (w : O × Coef n) (ξl ξf : Coef n) :
    K.pReplies A c x0 w (K.mRec A c x0 w ξl ξf) = K.mReplies A c x0 w ξl ξf := by
  classical
  have hfix : K.simStep A
      (fun k y => repR c x0 K.lev w.2 (K.lev : ℕ) (bat (K.mRec A c x0 w ξl ξf) k) y)
      (fun k y => repR c x0 K.lev w.2 ((K.lev : ℕ) + 1) (bat (K.mRec A c x0 w ξl ξf) k) y) w.1
      (K.mReplies A c x0 w ξl ξf) = K.mReplies A c x0 w ξl ξf := by
    funext k
    have hm : K.mReplies A c x0 w ξl ξf k =
        K.simStep A (fun _ => locM c x0 K.lev ξl) (fun _ => farM c x0 K.lev w.2 ξf) w.1
          (K.mReplies A c x0 w ξl ξf) k :=
      (congrFun (K.simReplies_fixed A _ _ w.1) k).symm
    refine Eq.trans ?_ hm.symm
    by_cases hk : k < K.τ
    · by_cases hf : K.failed (fun l => A.query l (w.1, K.mReplies A c x0 w ξl ξf)) k
      · rw [K.simStep_of_failed A _ _ _ _ hf, K.simStep_of_failed A _ _ _ _ hf]
      · have hadm : K.adm (K.mProp A c x0 w ξl ξf) k := ⟨hk.le, hf⟩
        have hpt : K.mPt A c x0 w ξl ξf k = A.query k (w.1, K.mReplies A c x0 w ξl ξf) :=
          K.ptOf_of_adm hadm
        by_cases hS : k ∈ K.S
        · rw [K.simStep_of_loc A _ _ _ _ hk hf hS, K.simStep_of_loc A _ _ _ _ hk hf hS]
          show repR c x0 K.lev w.2 (K.lev : ℕ) (bat (K.mRec A c x0 w ξl ξf) k)
              (A.query k (w.1, K.mReplies A c x0 w ξl ξf)) =
            locM c x0 K.lev ξl (A.query k (w.1, K.mReplies A c x0 w ξl ξf))
          rw [K.bat_mRec, K.isLoc_of_mem hS, if_pos rfl, hpt, repR_spec]
          unfold locM
          rw [Vpre_glue_low]
        · rw [K.simStep_of_far A _ _ _ _ hk hf hS, K.simStep_of_far A _ _ _ _ hk hf hS]
          show repR c x0 K.lev w.2 ((K.lev : ℕ) + 1) (bat (K.mRec A c x0 w ξl ξf) k)
              (A.query k (w.1, K.mReplies A c x0 w ξl ξf)) =
            farM c x0 K.lev w.2 ξf (A.query k (w.1, K.mReplies A c x0 w ξl ξf))
          rw [K.bat_mRec, K.isLoc_of_not_mem hS (ne_of_lt hk), if_neg Bool.false_ne_true, hpt,
            repR_spec]
          rfl
    · rw [K.simStep_of_ge A _ _ _ _ hk, K.simStep_of_ge A _ _ _ _ hk]
  exact eq_iterate_of_fixed (K.nonAnt_simStep A _ _ w.1) 0 hfix

lemma pPt_mRec (w : O × Coef n) (ξl ξf : Coef n) (k : Fin q) :
    K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) k = K.mPt A c x0 w ξl ξf k := by
  show K.ptOf (fun l => A.query l (w.1, K.pReplies A c x0 w (K.mRec A c x0 w ξl ξf))) k =
    K.ptOf (fun l => A.query l (w.1, K.mReplies A c x0 w ξl ξf)) k
  rw [K.pReplies_mRec]

/-- **The record of the process** with local batches measured against `ξl` and far batches
against `ξf`. -/
theorem record_eq (w : O × Coef n) (ξl ξf : Coef n) :
    (K.proc A c x0).record w ξl ξf = K.mRec A c x0 w ξl ξf := by
  have hnon : NonAnt (α := Fin (MM n) → ℝ) ((K.proc A c x0).step w ξl ξf) := by
    intro t r r' h
    funext b
    show (if (K.proc A c x0).label t (w, r) = true then
        ⟪ξl, (K.proc A c x0).batch t (w, r) b⟫ else ⟪ξf, (K.proc A c x0).batch t (w, r) b⟫) =
      (if (K.proc A c x0).label t (w, r') = true then
        ⟪ξl, (K.proc A c x0).batch t (w, r') b⟫ else ⟪ξf, (K.proc A c x0).batch t (w, r') b⟫)
    rw [(K.proc A c x0).batch_nonanticipating t w r r' h]
    rfl
  have hfix : (K.proc A c x0).step w ξl ξf (K.mRec A c x0 w ξl ξf) = K.mRec A c x0 w ξl ξf := by
    funext k b
    show (if K.isLoc k = true then
        ⟪ξl, mvec K.lev (K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) k) ((eM n).symm b)⟫
        else ⟪ξf, mvec K.lev (K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) k) ((eM n).symm b)⟫) =
      ⟪(if K.isLoc k = true then ξl else ξf),
        mvec K.lev (K.mPt A c x0 w ξl ξf k) ((eM n).symm b)⟫
    rw [K.pPt_mRec]
    by_cases hl : K.isLoc k = true
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
  exact eq_iterate_of_fixed hnon 0 hfix

/-! ## The terminal event -/

/-- The terminal event read from the transcript: the gate of level `j` at the terminal point
is positive and the terminal point is far from `x0` at level `j`. -/
def termSet (j : Lvl n) : Set ((O × Coef n) × Rec q (fun _ => MM n)) :=
  {wz | 0 < gateS c j (valsOf (dataOf c x0 K.lev wz.1.2 (bat wz.2 K.τ)
        (K.pPt A c x0 wz.1 wz.2 K.τ)), K.pPt A c x0 wz.1 wz.2 K.τ) ∧
      rhoStar n ≤ dproj j (K.pPt A c x0 wz.1 wz.2 K.τ) x0}

lemma measurableSet_termSet (j : Lvl n) : MeasurableSet (K.termSet A c x0 j) := by
  have hpt := K.measurable_pPt A c x0 K.τ
  have hd : Measurable fun wz : (O × Coef n) × Rec q (fun _ => MM n) =>
      dataOf c x0 K.lev wz.1.2 (bat wz.2 K.τ) (K.pPt A c x0 wz.1 wz.2 K.τ) := by
    have hg : Measurable fun wz : (O × Coef n) × Rec q (fun _ => MM n) =>
        ((wz.1.2, bat wz.2 K.τ, K.pPt A c x0 wz.1 wz.2 K.τ) :
          Coef n × (MIdx n → ℝ) × Point (dn n)) :=
      measurable_fst.snd.prodMk
        (((measurable_bat (n := n) (q := q) K.τ).comp measurable_snd).prodMk hpt)
    have h := (measurable_dataOf (n := n) c x0 K.lev).comp hg
    exact h
  have hg : Measurable fun wz : (O × Coef n) × Rec q (fun _ => MM n) =>
      gateS c j (valsOf (dataOf c x0 K.lev wz.1.2 (bat wz.2 K.τ)
        (K.pPt A c x0 wz.1 wz.2 K.τ)), K.pPt A c x0 wz.1 wz.2 K.τ) := by
    have h := (contDiff_gateS (n := n) c j).continuous.measurable.comp
      ((measurable_valsOf.comp hd).prodMk hpt)
    exact h
  have hpsi := measurable_psi (n := n) j
  have hdp : Measurable fun wz : (O × Coef n) × Rec q (fun _ => MM n) =>
      dproj j (K.pPt A c x0 wz.1 wz.2 K.τ) x0 := by
    unfold dproj
    exact ((hpsi.comp hpt).sub measurable_const).norm.min
      ((hpsi.comp hpt).add measurable_const).norm
  exact (measurableSet_lt measurable_const hg).inter (measurableSet_le measurable_const hdp)

/-- The terminal event on the record of the model. -/
theorem mem_termSet_mRec {j : Lvl n} (hj : j < K.lev) (w : O × Coef n) (ξl ξf : Coef n) :
    (w, K.mRec A c x0 w ξl ξf) ∈ K.termSet A c x0 j ↔
      0 < gate c (ξl - shift c x0) j (K.mPt A c x0 w ξl ξf K.τ) ∧
        rhoStar n ≤ dproj j (K.mPt A c x0 w ξl ξf K.τ) x0 := by
  have hb : bat (K.mRec A c x0 w ξl ξf) K.τ =
      measOf K.lev ξl (K.mPt A c x0 w ξl ξf K.τ) := by
    rw [K.bat_mRec, K.isLoc_τ, if_pos rfl]
  have hg : gateS c j (valsOf (dataOf c x0 K.lev w.2
        (measOf K.lev ξl (K.mPt A c x0 w ξl ξf K.τ)) (K.mPt A c x0 w ξl ξf K.τ)),
        K.mPt A c x0 w ξl ξf K.τ) =
      gate c (ξl - shift c x0) j (K.mPt A c x0 w ξl ξf K.τ) := by
    rw [gate_eq_gateS]
    refine gateS_congr c j _ fun p => ?_
    exact dataOf_low c x0 (κ := ((j, p), none)) hj w.2 ξl _
  show (0 < gateS c j (valsOf (dataOf c x0 K.lev w.2 (bat (K.mRec A c x0 w ξl ξf) K.τ)
        (K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) K.τ)),
        K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) K.τ) ∧
      rhoStar n ≤ dproj j (K.pPt A c x0 w (K.mRec A c x0 w ξl ξf) K.τ) x0) ↔ _
  rw [K.pPt_mRec, hb, hg]

/-! ## The shared model -/

/-- **The shared model.** When both groups measure `Ξt`, the terminal point is the `τ`-th
query of the run of `A` on `V_i` with the glued coefficients, provided the queries of `S` are
inactive and no check fails up to round `τ`. -/
theorem mPt_shared
    (h3 : ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ K.lev x = 0 →
      Vpre c Ξ ((K.lev : ℕ) + 1) x = Vpre c Ξ K.lev x ∧
        gradient (Vpre c Ξ ((K.lev : ℕ) + 1)) x = gradient (Vpre c Ξ K.lev) x)
    (w : O × Coef n) (Ξt : Coef n)
    (hS : ∀ s ∈ K.S, gateProd c (glue K.lev (Ξt, w.2) - shift c x0) K.lev
      (A.queries (Vpre c (glue K.lev (Ξt, w.2) - shift c x0) ((K.lev : ℕ) + 1)) w.1 s) = 0)
    (hnf : ¬ K.failed
      (A.queries (Vpre c (glue K.lev (Ξt, w.2) - shift c x0) ((K.lev : ℕ) + 1)) w.1) K.τ) :
    K.mPt A c x0 w Ξt Ξt K.τ =
      A.queries (Vpre c (glue K.lev (Ξt, w.2) - shift c x0) ((K.lev : ℕ) + 1)) w.1 K.τ := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Point (dn n) → ℝ,
      f = Vpre c (glue K.lev (Ξt, w.2) - shift c x0) ((K.lev : ℕ) + 1) := ⟨_, rfl⟩
  rw [← hf] at hS hnf ⊢
  have hr' : roundMap A f w.1 (A.replies f w.1) = A.replies f w.1 :=
    iterate_fixed (nonAnt_roundMap A f w.1) 0
  have hr : K.simStep A (fun _ => locM c x0 K.lev Ξt) (fun _ => farM c x0 K.lev w.2 Ξt) w.1
      (K.mReplies A c x0 w Ξt Ξt) = K.mReplies A c x0 w Ξt Ξt :=
    K.simReplies_fixed A _ _ w.1
  have hag : ∀ k, k < K.τ → K.mReplies A c x0 w Ξt Ξt k = A.replies f w.1 k := by
    refine fixed_agree_lt hr hr' K.τ fun k hk hbelow => ?_
    have hq : ∀ l, l ≤ k →
        A.query l (w.1, K.mReplies A c x0 w Ξt Ξt) = A.queries f w.1 l := fun l hl =>
      A.query_nonanticipating l w.1 _ _ fun s hs => hbelow s (lt_of_lt_of_le hs hl)
    have hf1 : ¬ K.failed (fun l => A.query l (w.1, K.mReplies A c x0 w Ξt Ξt)) k := by
      rw [K.failed_congr (y' := A.queries f w.1) hq]
      exact fun hfk => hnf (K.failed_mono hk.le hfk)
    by_cases hkS : k ∈ K.S
    · rw [K.simStep_of_loc A _ _ _ _ hk hf1 hkS, hq k le_rfl]
      show locM c x0 K.lev Ξt (A.queries f w.1 k) =
        (f (A.queries f w.1 k), gradient f (A.queries f w.1 k))
      obtain ⟨e1, e2⟩ := h3 _ _ (hS k hkS)
      rw [← hf] at e1 e2
      unfold locM
      rw [← Vpre_glue_low c x0 K.lev Ξt w.2, ← e1, ← e2]
    · rw [K.simStep_of_far A _ _ _ _ hk hf1 hkS, hq k le_rfl]
      show farM c x0 K.lev w.2 Ξt (A.queries f w.1 k) =
        (f (A.queries f w.1 k), gradient f (A.queries f w.1 k))
      unfold farM
      rw [← hf]
  have hq : ∀ l, l ≤ K.τ → K.mProp A c x0 w Ξt Ξt l = A.queries f w.1 l := fun l hl =>
    A.query_nonanticipating l w.1 _ _ fun s hs => hag s (lt_of_lt_of_le hs hl)
  unfold mPt
  rw [K.ptOf_congr (y' := A.queries f w.1) hq]
  exact K.ptOf_of_adm ⟨le_rfl, hnf⟩

/-! ## The independent model -/

/-- The replies reconstructed by the algorithm of the independent model: the replies of the
local rounds are those of its own oracle, the replies of the far rounds are computed from its
seed. -/
noncomputable def subReplies (w : (O × Coef n) × Coef n) (r : Replies n q) : Replies n q :=
  K.simReplies A (fun l _ => r l) (fun _ => farM c x0 K.lev w.1.2 w.2) w.1.1

/-- The queries of the algorithm of the independent model: the proposed point at the rounds of
`S`, the origin otherwise. -/
noncomputable def subQuery (k : Fin q) (z : ((O × Coef n) × Coef n) × Replies n q) :
    Point (dn n) :=
  if k ∈ K.S then A.query k (z.1.1.1, K.subReplies A c x0 z.1 z.2) else 0

/-- The output of the algorithm of the independent model: the terminal point. -/
noncomputable def subOut (z : ((O × Coef n) × Coef n) × Replies n q) : Point (dn n) :=
  K.ptOf (fun l => A.query l (z.1.1.1, K.subReplies A c x0 z.1 z.2)) K.τ

lemma subReplies_agree (w : (O × Coef n) × Coef n) {r r' : Replies n q} (t : Fin q)
    (h : ∀ s, s < t → r s = r' s) :
    ∀ s, s < t → K.subReplies A c x0 w r s = K.subReplies A c x0 w r' s :=
  K.simReplies_agree A w.1.1 t fun l hl _ => ⟨h l hl, rfl⟩

lemma measurable_subReplies :
    Measurable fun z : ((O × Coef n) × Coef n) × Replies n q =>
      K.subReplies A c x0 z.1 z.2 := by
  have hfar : Measurable fun zz : (((O × Coef n) × Coef n) × Replies n q) × Point (dn n) =>
      farM c x0 K.lev zz.1.1.1.2 zz.1.1.2 zz.2 := by
    have hg : Measurable fun zz : (((O × Coef n) × Coef n) × Replies n q) × Point (dn n) =>
        ((glue K.lev (zz.1.1.2, zz.1.1.1.2), zz.2) : Coef n × Point (dn n)) :=
      ((measurable_glue K.lev).comp
        ((measurable_fst.fst.snd).prodMk measurable_fst.fst.fst.snd)).prodMk measurable_snd
    have h := (measurable_reply_prefix (n := n) c x0 ((K.lev : ℕ) + 1)).comp hg
    exact h
  have hloc : ∀ k : Fin q,
      Measurable fun zz : (((O × Coef n) × Coef n) × Replies n q) × Point (dn n) =>
        zz.1.2 k := fun k => (measurable_pi_apply k).comp measurable_fst.snd
  exact K.measurable_simReplies A
    (fun p : ((O × Coef n) × Coef n) × Replies n q => p.1.1.1) measurable_fst.fst.fst
    (fun p l _ => p.2 l) (fun p _ y => farM c x0 K.lev p.1.1.2 p.1.2 y) hloc (fun _ => hfar)

lemma measurable_subQuery (k : Fin q) : Measurable (K.subQuery A c x0 k) := by
  by_cases hk : k ∈ K.S
  · have e : K.subQuery A c x0 k =
        fun z => A.query k (z.1.1.1, K.subReplies A c x0 z.1 z.2) :=
      funext fun z => if_pos hk
    rw [e]
    have h := (A.query_measurable k).comp
      (measurable_fst.fst.fst.prodMk (K.measurable_subReplies A c x0))
    exact h
  · have e : K.subQuery A c x0 k = fun _ => 0 := funext fun z => if_neg hk
    rw [e]
    exact measurable_const

lemma measurable_subOut : Measurable (K.subOut A c x0) := by
  have hy : ∀ l : Fin q, Measurable fun z : ((O × Coef n) × Coef n) × Replies n q =>
      A.query l (z.1.1.1, K.subReplies A c x0 z.1 z.2) := by
    intro l
    have h := (A.query_measurable l).comp
      (measurable_fst.fst.fst.prodMk (K.measurable_subReplies A c x0))
    exact h
  exact K.measurable_ptOf
    (fun (z : ((O × Coef n) × Coef n) × Replies n q) l =>
      A.query l (z.1.1.1, K.subReplies A c x0 z.1 z.2)) hy K.τ

lemma subQuery_nonant (t : Fin q) (w : (O × Coef n) × Coef n) (r r' : Replies n q)
    (h : ∀ s, s < t → r s = r' s) :
    K.subQuery A c x0 t (w, r) = K.subQuery A c x0 t (w, r') := by
  have hq : A.query t (w.1.1, K.subReplies A c x0 w r) =
      A.query t (w.1.1, K.subReplies A c x0 w r') :=
    A.query_nonanticipating t w.1.1 _ _ (K.subReplies_agree A c x0 w t h)
  show (if t ∈ K.S then A.query t (w.1.1, K.subReplies A c x0 w r) else 0) =
    (if t ∈ K.S then A.query t (w.1.1, K.subReplies A c x0 w r') else 0)
  rw [hq]

/-- **The algorithm of the independent model**: it queries `V_{i−1}` at the rounds of `S`. -/
noncomputable def subAlg : FieldAlg n ((O × Coef n) × Coef n) q where
  query := K.subQuery A c x0
  out := K.subOut A c x0
  query_measurable := K.measurable_subQuery A c x0
  out_measurable := K.measurable_subOut A c x0
  query_nonanticipating := K.subQuery_nonant A c x0

lemma subAlg_query_of_not_mem {k : Fin q} (hk : k ∉ K.S)
    (z : ((O × Coef n) × Coef n) × Replies n q) : (K.subAlg A c x0).query k z = 0 :=
  if_neg hk

/-- **The independent model.** The terminal point is the output of the algorithm `subAlg` run
on `V_{i−1}` with the coefficients `ξl`, the far coefficients being part of its seed. -/
theorem subAlg_output (w : O × Coef n) (ξl ξf : Coef n) :
    (K.subAlg A c x0).output (Vpre c (ξl - shift c x0) K.lev) (w, ξf) =
      K.mPt A c x0 w ξl ξf K.τ := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Point (dn n) → ℝ, f = Vpre c (ξl - shift c x0) K.lev := ⟨_, rfl⟩
  rw [← hf]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Replies n q, ρ = (K.subAlg A c x0).replies f (w, ξf) := ⟨_, rfl⟩
  have hρfix : ∀ t, ρ t = (f ((K.subAlg A c x0).query t ((w, ξf), ρ)),
      gradient f ((K.subAlg A c x0).query t ((w, ξf), ρ))) := by
    intro t
    rw [hρ]
    exact replies_fixed (K.subAlg A c x0) f (w, ξf) t
  have hsub : K.subReplies A c x0 (w, ξf) ρ = K.mReplies A c x0 w ξl ξf := by
    have hfix0 : K.simStep A (fun l _ => ρ l) (fun _ => farM c x0 K.lev w.2 ξf) w.1
        (K.subReplies A c x0 (w, ξf) ρ) = K.subReplies A c x0 (w, ξf) ρ :=
      K.simReplies_fixed A _ _ w.1
    have hfix : K.simStep A (fun _ => locM c x0 K.lev ξl) (fun _ => farM c x0 K.lev w.2 ξf) w.1
        (K.subReplies A c x0 (w, ξf) ρ) = K.subReplies A c x0 (w, ξf) ρ := by
      funext k
      refine Eq.trans ?_ (congrFun hfix0 k)
      by_cases hk : k < K.τ
      · by_cases hfl : K.failed (fun l => A.query l (w.1, K.subReplies A c x0 (w, ξf) ρ)) k
        · rw [K.simStep_of_failed A _ _ _ _ hfl, K.simStep_of_failed A _ _ _ _ hfl]
        · by_cases hS : k ∈ K.S
          · rw [K.simStep_of_loc A _ _ _ _ hk hfl hS, K.simStep_of_loc A _ _ _ _ hk hfl hS]
            show locM c x0 K.lev ξl (A.query k (w.1, K.subReplies A c x0 (w, ξf) ρ)) = ρ k
            have hqk : (K.subAlg A c x0).query k ((w, ξf), ρ) =
                A.query k (w.1, K.subReplies A c x0 (w, ξf) ρ) := if_pos hS
            rw [hρfix k, hqk, hf]
            rfl
          · rw [K.simStep_of_far A _ _ _ _ hk hfl hS, K.simStep_of_far A _ _ _ _ hk hfl hS]
      · rw [K.simStep_of_ge A _ _ _ _ hk, K.simStep_of_ge A _ _ _ _ hk]
    exact (eq_iterate_of_fixed (K.nonAnt_simStep A _ _ w.1) 0 hfix).symm
  show K.ptOf (fun l => A.query l (w.1, K.subReplies A c x0 (w, ξf)
      ((K.subAlg A c x0).replies f (w, ξf)))) K.τ =
    K.ptOf (fun l => A.query l (w.1, K.mReplies A c x0 w ξl ξf)) K.τ
  rw [← hρ, hsub]

end Cand

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Graph ====================

section

/-!
# The query graph

Zhou, Suzuki, arXiv:2611.05813, §5.4.1 (p. 45). For queries `y_1, …, y_q` and a radius `r`, two
distinct indices are joined when both cutoffs `C_i` are positive and `d_i(y_s, y_{s'}) < r`.
Two indices in the same connected component satisfy `d_i ≤ (q − 1) r`, by the triangle
inequality along a path. Hence two queries at distance more than `(q − 1) r` lie in distinct
components, and of two disjoint sets of indices one has fewer than `T` elements when `q < 2T`.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

variable {n : ℕ} {q : ℕ}

lemma dproj_self (i : Lvl n) (x : Point (dn n)) : dproj i x x = 0 := by
  unfold dproj
  rw [sub_self, norm_zero]
  exact min_eq_left (norm_nonneg _)

/-- The query graph of level `i` with radius `r`. -/
def qGraph (i : Lvl n) (y : Fin q → Point (dn n)) (r : ℝ) : SimpleGraph (Fin q) where
  Adj := fun s s' => s ≠ s' ∧ 0 < Ccut i (y s) * Ccut i (y s') ∧ dproj i (y s) (y s') < r
  symm := ⟨fun s s' h =>
    ⟨h.1.symm, by rw [mul_comm]; exact h.2.1, by rw [dproj_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun s h => h.1 rfl⟩

lemma qGraph_adj {i : Lvl n} {y : Fin q → Point (dn n)} {r : ℝ} {s s' : Fin q} :
    (qGraph i y r).Adj s s' ↔
      s ≠ s' ∧ 0 < Ccut i (y s) * Ccut i (y s') ∧ dproj i (y s) (y s') < r := Iff.rfl

/-- Along a walk the distance grows by less than `r` at each step. -/
lemma dproj_le_of_walk (i : Lvl n) (y : Fin q → Point (dn n)) {r : ℝ} :
    ∀ {a b : Fin q} (p : (qGraph i y r).Walk a b), dproj i (y a) (y b) ≤ p.length * r := by
  intro a b p
  induction p with
  | nil =>
    rw [dproj_self]
    simp
  | @cons u v w h p ih =>
    have h1 := (qGraph_adj.1 h).2.2
    have h2 := dproj_triangle i (y u) (y v) (y w)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    nlinarith [h2, h1, ih]

/-- **The diameter of a component.** -/
theorem dproj_le_of_reachable (i : Lvl n) (y : Fin q → Point (dn n)) {r : ℝ} (hr : 0 ≤ r)
    {a b : Fin q} (h : (qGraph i y r).Reachable a b) :
    dproj i (y a) (y b) ≤ ((q : ℝ) - 1) * r := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have h1 := dproj_le_of_walk i y p
  have h2 : p.length < Fintype.card (Fin q) := hp.length_lt
  rw [Fintype.card_fin] at h2
  have h3 : (p.length : ℝ) ≤ (q : ℝ) - 1 := by
    have : p.length + 1 ≤ q := h2
    have h4 : ((p.length + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    push_cast at h4
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h3 hr)

/-- Queries farther apart than the diameter bound lie in distinct components. -/
lemma not_reachable_of_far (i : Lvl n) (y : Fin q → Point (dn n)) {r : ℝ} (hr : 0 ≤ r)
    {a b : Fin q} (h : ((q : ℝ) - 1) * r < dproj i (y a) (y b)) :
    ¬ (qGraph i y r).Reachable a b := fun hc =>
  absurd (dproj_le_of_reachable i y hr hc) (not_le.2 h)

/-- An index adjacent to a component belongs to it. -/
lemma reachable_of_adj {i : Lvl n} {y : Fin q → Point (dn n)} {r : ℝ} {a s s' : Fin q}
    (hs : (qGraph i y r).Reachable a s) (hadj : (qGraph i y r).Adj s s') :
    (qGraph i y r).Reachable a s' :=
  hs.trans hadj.reachable

/-- Of two disjoint sets of indices, one has fewer than `T` elements when `q < 2 T`. -/
lemma card_lt_of_disjoint {C1 C2 : Finset (Fin q)} (hd : Disjoint C1 C2) {T : ℕ}
    (hq : q < 2 * T) : C1.card < T ∨ C2.card < T := by
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have h1 : (C1 ∪ C2).card = C1.card + C2.card := Finset.card_union_of_disjoint hd
  have h2 : (C1 ∪ C2).card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Far ====================

section

/-!
# Far components at the preceding level (Fact 15)

Zhou, Suzuki, arXiv:2611.05813, Fact 15 (p. 64), (78).

* If `d_i(Z, x0) ≥ ρ_*`, `d_i(Z, y)² < 1/(5 Q^16)` and `d_i(y, x) ≤ Q^{-32}`, then
  `d_i(x, x0) ≥ ρ_*/2`, by the triangle inequality.
* Ancestor decay: if `d_i(x, x0) ≥ ρ_*/2`, then `|T_{i−1}(x, x0)| ≤ |T_i(x, x0)|^K ≤ e^{-Kρ_*²/8}
  ≤ 1/2`, so `d_{i−1}(x, x0) ≥ 1 ≥ ρ_*`.
-/

open OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

variable {n : ℕ}

lemma rhoStar_eq (n : ℕ) : rhoStar n = ((QQ n : ℝ) ^ 4)⁻¹ := rfl

/-- The first active point of a selected component is far from `x0` at level `i`. -/
theorem far_triangle (i : Lvl n) {Z y x x0 : Point (dn n)} (hfar : rhoStar n ≤ dproj i Z x0)
    (h1 : dproj i Z y ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16)) (h2 : dproj i y x ≤ ((QQ n : ℝ) ^ 32)⁻¹) :
    rhoStar n / 2 ≤ dproj i x x0 := by
  have hQ := QQ_two_le (n := n)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((QQ n : ℝ) ^ 4)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hu16 : u ≤ 1 / 16 := by
    rw [hu, inv_eq_one_div]
    have h4 : (16 : ℝ) ≤ (QQ n : ℝ) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (QQ n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hQ 4
    exact one_div_le_one_div_of_le (by norm_num) h4
  have e16 : 1 / (5 * (QQ n : ℝ) ^ 16) = u ^ 4 / 5 := by
    rw [hu, inv_pow, ← pow_mul]
    field_simp
  have e32 : ((QQ n : ℝ) ^ 32)⁻¹ = u ^ 8 := by
    rw [hu, inv_pow, ← pow_mul]
  rw [rhoStar_eq, ← hu] at hfar ⊢
  rw [e16] at h1
  rw [e32] at h2
  have hd1 := dproj_nonneg i Z y
  have hZy : dproj i Z y ≤ u ^ 2 / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (u ^ 2 / 2) ^ 2 = u ^ 4 / 4 := by ring
    rw [this]
    have hu4 : 0 < u ^ 4 := by positivity
    linarith
  have ht1 := dproj_triangle i Z y x0
  have ht2 := dproj_triangle i y x x0
  have hu2 : u ^ 2 ≤ u / 16 := by nlinarith
  have hu8 : u ^ 8 ≤ u / 16 := by
    have h7 : u ^ 7 ≤ 1 / 16 := by
      calc u ^ 7 ≤ (1 / 16 : ℝ) ^ 7 := pow_le_pow_left₀ hu0.le hu16 7
        _ ≤ 1 / 16 := by norm_num
    have e : u ^ 8 = u * u ^ 7 := by ring
    rw [e]
    nlinarith
  linarith

/-- **Ancestor decay**: far at level `i` implies far at the preceding level. -/
theorem far_ancestor {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ)) {x x0 : Point (dn n)}
    (hxi : Ccut i x ≠ 0) (hx0i : Ccut i x0 ≠ 0) (hxj : Ccut j x ≠ 0) (hx0j : Ccut j x0 ≠ 0)
    (hd : rhoStar n / 2 ≤ dproj i x x0) : rhoStar n ≤ dproj j x x0 := by
  have hQ := QQ_two_le (n := n)
  have hρ0 : 0 < rhoStar n := by
    rw [rhoStar_eq]
    positivity
  have hρ1 : rhoStar n ≤ 1 := by
    rw [rhoStar_eq, inv_eq_one_div, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  -- the correlation at level `i`
  have hTi := abs_Tcorr_le_of_dproj hxi hx0i (by positivity) hd
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = (rhoStar n / 2) ^ 2 / 2 := ⟨_, rfl⟩
  rw [← hx'] at hTi
  have hx'0 : 0 ≤ x' := by
    rw [hx']
    positivity
  -- `K x' ≥ 1`
  have hK : (1 : ℝ) ≤ (KK n : ℝ) * x' := by
    have hKc : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]
    rw [hx', rhoStar_eq, hKc]
    have e : (QQ n : ℝ) ^ 74 * ((((QQ n : ℝ) ^ 4)⁻¹ / 2) ^ 2 / 2) = (QQ n : ℝ) ^ 66 / 8 := by
      field_simp
      ring
    rw [e]
    have h66 : (8 : ℝ) ≤ (QQ n : ℝ) ^ 66 := by
      calc (8 : ℝ) ≤ 2 ^ 66 := by norm_num
        _ ≤ (QQ n : ℝ) ^ 66 := pow_le_pow_left₀ (by norm_num) hQ 66
    linarith
  -- the correlation at the preceding level
  have hTj : |Tcorr j x x0| ≤ 1 / 2 := by
    have h1 := abs_Tcorr_pred_le hji x x0
    have h2 : |Tcorr i x x0| ^ KK n ≤ Real.exp (-x') ^ KK n :=
      pow_le_pow_left₀ (abs_nonneg _) (hTi.trans (Real.one_sub_le_exp_neg x')) _
    have h3 : Real.exp (-x') ^ KK n = Real.exp (-((KK n : ℝ) * x')) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h4 : Real.exp (-((KK n : ℝ) * x')) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      exact one_div_le_one_div_of_le (by norm_num) he
    rw [h3] at h2
    exact h1.trans (h2.trans (h4.trans h5))
  have hsq := sq_dproj hxj hx0j
  have hdn := dproj_nonneg j x x0
  have h1 : (1 : ℝ) ≤ dproj j x x0 ^ 2 := by
    rw [hsq]
    linarith
  have h2 : (1 : ℝ) ≤ dproj j x x0 := by
    by_contra hlt
    have h3 : dproj j x x0 < 1 := not_le.1 hlt
    nlinarith
  linarith

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Cover ====================

section

/-!
# The witnessing candidate

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 5.11, *Covering* (p. 47), with `x0` in place of
the hidden point (Section 7.4). Let the output `Z` pass the gate of level `i`, be far from `x0`,
and let two active queries close to `Z` be separated (Fact 14). In the graph of the queries
with radius `r` they lie in distinct components, and one of the components has fewer than `T`
elements when the algorithm makes fewer than `2T` nonzero queries. Let `τ` be the first active
query of that component and `S` the earlier elements of the component. Then

* the queries of `S` are inactive and `|S| < T`;
* no check of the candidate `(τ, S)` fails up to round `τ`;
* the query `y_τ` passes the gate of level `i − 1` and is far from `x0` at level `i − 1`.
-/

open MeasureTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate SampQueryLB.Dev.Mass

variable {n q : ℕ}

/-- Along a walk of the query graph the cutoffs stay nonzero. -/
lemma Ccut_ne_zero_of_walk (i : Lvl n) (y : Fin q → Point (dn n)) {r : ℝ} :
    ∀ {a b : Fin q} (_ : (qGraph i y r).Walk a b), Ccut i (y a) ≠ 0 → Ccut i (y b) ≠ 0 := by
  intro a b p
  induction p with
  | nil => exact fun h => h
  | @cons u v w h p ih =>
    intro _
    have hpos : 0 < Ccut i (y u) * Ccut i (y v) := (qGraph_adj.1 h).2.1
    refine ih fun h0 => ?_
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos

lemma Ccut_ne_zero_of_reachable (i : Lvl n) (y : Fin q → Point (dn n)) {r : ℝ} {a b : Fin q}
    (h : (qGraph i y r).Reachable a b) (ha : Ccut i (y a) ≠ 0) : Ccut i (y b) ≠ 0 := by
  obtain ⟨p⟩ := h
  exact Ccut_ne_zero_of_walk i y p ha

/-- A positive gate product has a positive gate at every lower level. -/
lemma gate_pos_of_gateProd_pos (c : Consts) (Ξ : Coef n) {j i : Lvl n} (hji : j < i)
    {x : Point (dn n)} (h : 0 < gateProd c Ξ i x) : 0 < gate c Ξ j x := by
  refine lt_of_le_of_ne (gate_nonneg c Ξ j x) fun h0 => ?_
  have hz : gateProd c Ξ i x = 0 := by
    unfold gateProd
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩) h0.symm
  rw [hz] at h
  exact lt_irrefl _ h

open Classical in
/-- **The candidate of a small component.** -/
theorem cover_component (c : Consts) (Ξ : Coef n) {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ))
    {x0 Z : Point (dn n)} (y : Fin q → Point (dn n)) {r : ℝ} (hr : 0 ≤ r)
    (hqr : ((q : ℝ) - 1) * r ≤ ((QQ n : ℝ) ^ 32)⁻¹)
    (h45 : ∀ x : Point (dn n), 0 < gate c Ξ j x → Ccut j x = 1)
    (hx0i : Ccut i x0 ≠ 0) (hx0j : Ccut j x0 ≠ 0) (hfar : rhoStar n ≤ dproj i Z x0)
    {ja : Fin q} (hact : 0 < gateProd c Ξ i (y ja)) (hca : 0 < Ccut i Z * Ccut i (y ja))
    (hda : dproj i Z (y ja) ^ 2 < 1 / (5 * (QQ n : ℝ) ^ 16)) {T : ℕ}
    (hcard : (Finset.univ.filter fun s : Fin q => (qGraph i y r).Reachable ja s).card < T) :
    ∃ K : Cand n q, K.lev = i ∧ K.rad = r ∧ (∀ s ∈ K.S, s < K.τ) ∧ K.S.card < T ∧
      (∀ s ∈ K.S, gateProd c Ξ i (y s) = 0) ∧ ¬ K.failed y K.τ ∧
      0 < gate c Ξ j (y K.τ) ∧ rhoStar n ≤ dproj j (y K.τ) x0 := by
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin q),
      C = Finset.univ.filter fun s : Fin q => (qGraph i y r).Reachable ja s := ⟨_, rfl⟩
  rw [← hC] at hcard
  have hmemC : ∀ s : Fin q, s ∈ C ↔ (qGraph i y r).Reachable ja s := by
    intro s
    rw [hC, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ s, h⟩⟩
  have hjaC : ja ∈ C := (hmemC ja).2 (SimpleGraph.Reachable.refl ja)
  -- the first active query of the component
  obtain ⟨Aset, hAset⟩ : ∃ Aset : Finset (Fin q),
      Aset = C.filter fun s : Fin q => 0 < gateProd c Ξ i (y s) := ⟨_, rfl⟩
  have hne : Aset.Nonempty := ⟨ja, by rw [hAset]; exact Finset.mem_filter.2 ⟨hjaC, hact⟩⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin q, τ = Aset.min' hne := ⟨_, rfl⟩
  have hτA : τ ∈ Aset := by
    rw [hτ]
    exact Finset.min'_mem Aset hne
  have hτC : τ ∈ C := by
    rw [hAset] at hτA
    exact (Finset.mem_filter.1 hτA).1
  have hτact : 0 < gateProd c Ξ i (y τ) := by
    rw [hAset] at hτA
    exact (Finset.mem_filter.1 hτA).2
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin q), S = C.filter fun s : Fin q => s < τ := ⟨_, rfl⟩
  have hmemS : ∀ s : Fin q, s ∈ S ↔ s ∈ C ∧ s < τ := by
    intro s
    rw [hS, Finset.mem_filter]
  have hji' : j < i := by
    rw [Fin.lt_def]
    omega
  have hja0 : Ccut i (y ja) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hca
    exact lt_irrefl _ hca
  refine ⟨⟨i, r, τ, S⟩, rfl, rfl, fun s hs => ((hmemS s).1 hs).2, ?_, ?_, ?_, ?_, ?_⟩
  · -- `S` is a proper subset of the component
    have hsub : S ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun s hs => ((hmemS s).1 hs).1, fun heq => ?_⟩
      have h1 : τ ∈ S := by
        rw [heq]
        exact hτC
      exact lt_irrefl _ ((hmemS τ).1 h1).2
    exact lt_trans (Finset.card_lt_card hsub) hcard
  · -- the queries of `S` are inactive
    intro s hs
    obtain ⟨hsC, hsτ⟩ := (hmemS s).1 hs
    refine le_antisymm (not_lt.1 fun hpos => ?_) (gateProd_nonneg c Ξ i (y s))
    have hsA : s ∈ Aset := by
      rw [hAset]
      exact Finset.mem_filter.2 ⟨hsC, hpos⟩
    have hle : τ ≤ s := by
      rw [hτ]
      exact Finset.min'_le Aset s hsA
    exact lt_irrefl _ (lt_of_lt_of_le hsτ hle)
  · -- no check fails up to round `τ`
    rintro ⟨k', hk', l, hl, hlab, hpos, hd⟩
    have hloc : ∀ s : Fin q, s ≤ τ → ((⟨i, r, τ, S⟩ : Cand n q).isLoc s = true ↔ s ∈ C) := by
      intro s hs
      show decide (s ∈ S ∨ s = τ) = true ↔ s ∈ C
      rw [decide_eq_true_iff]
      constructor
      · rintro (h | h)
        · exact ((hmemS s).1 h).1
        · rw [h]
          exact hτC
      · intro h
        rcases lt_or_eq_of_le hs with h1 | h1
        · exact Or.inl ((hmemS s).2 ⟨h, h1⟩)
        · exact Or.inr h1
    have hadj : (qGraph i y r).Adj k' l := qGraph_adj.2 ⟨ne_of_gt hl, hpos, hd⟩
    have hiff : k' ∈ C ↔ l ∈ C := by
      rw [hmemC, hmemC]
      exact ⟨fun h => reachable_of_adj h hadj, fun h => reachable_of_adj h hadj.symm⟩
    have h1 := hloc k' hk'
    have h2 := hloc l (le_trans hl.le hk')
    apply hlab
    have h3 : ((⟨i, r, τ, S⟩ : Cand n q).isLoc l = true ↔
        (⟨i, r, τ, S⟩ : Cand n q).isLoc k' = true) := by
      rw [h1, h2]
      exact hiff.symm
    exact Bool.eq_iff_iff.2 h3
  · exact gate_pos_of_gateProd_pos c Ξ hji' hτact
  · -- the terminal query is far at the lower level
    have hreach : (qGraph i y r).Reachable ja τ := (hmemC τ).1 hτC
    have h2 : dproj i (y ja) (y τ) ≤ ((QQ n : ℝ) ^ 32)⁻¹ :=
      (dproj_le_of_reachable i y hr hreach).trans hqr
    have h3 : rhoStar n / 2 ≤ dproj i (y τ) x0 := far_triangle i hfar hda h2
    have hτi : Ccut i (y τ) ≠ 0 := Ccut_ne_zero_of_reachable i y hreach hja0
    have hτj : Ccut j (y τ) ≠ 0 := by
      rw [h45 (y τ) (gate_pos_of_gateProd_pos c Ξ hji' hτact)]
      exact one_ne_zero
    exact far_ancestor hji hτi hx0i hτj hx0j h3

open Classical in
/-- **Covering.** A distant output passing the gate with an active pair is witnessed by a
candidate whose local set has fewer than `T` elements, when the algorithm has fewer than `2T`
nonzero queries. -/
theorem cover (c : Consts) (Ξ : Coef n) {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ))
    {x0 Z : Point (dn n)} (y : Fin q → Point (dn n)) {r : ℝ} (hr : 0 ≤ r)
    (hqr : ((q : ℝ) - 1) * r ≤ ((QQ n : ℝ) ^ 32)⁻¹)
    (h45 : ∀ x : Point (dn n), 0 < gate c Ξ j x → Ccut j x = 1)
    (hx0i : Ccut i x0 ≠ 0) (hx0j : Ccut j x0 ≠ 0) (hfar : rhoStar n ≤ dproj i Z x0)
    (hpair : ActivePair c Ξ i Z y) {Sset : Finset (Fin q)} {T : ℕ} (hT : Sset.card < 2 * T)
    (hsparse : ∀ k : Fin q, k ∉ Sset → y k = 0) :
    ∃ K : Cand n q, K.lev = i ∧ K.rad = r ∧ (∀ s ∈ K.S, s < K.τ) ∧ K.S.card < T ∧
      (∀ s ∈ K.S, gateProd c Ξ i (y s) = 0) ∧ ¬ K.failed y K.τ ∧
      0 < gate c Ξ j (y K.τ) ∧ rhoStar n ≤ dproj j (y K.τ) x0 := by
  obtain ⟨j1, j2, a1, a2, c1, c2, d1, d2, hsep⟩ := hpair
  obtain ⟨C1, hC1⟩ : ∃ C : Finset (Fin q),
      C = Finset.univ.filter fun s : Fin q => (qGraph i y r).Reachable j1 s := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C : Finset (Fin q),
      C = Finset.univ.filter fun s : Fin q => (qGraph i y r).Reachable j2 s := ⟨_, rfl⟩
  have hne : ∀ {ja : Fin q}, 0 < Ccut i Z * Ccut i (y ja) → Ccut i (y ja) ≠ 0 := by
    intro ja hca h0
    rw [h0, mul_zero] at hca
    exact lt_irrefl _ hca
  have hsub : ∀ {ja s : Fin q}, Ccut i (y ja) ≠ 0 → (qGraph i y r).Reachable ja s →
      s ∈ Sset := by
    intro ja s hja hs
    by_contra hns
    have h0 := Ccut_ne_zero_of_reachable i y hs hja
    rw [hsparse s hns, Ccut_zero] at h0
    exact h0 rfl
  have hnot : ¬ (qGraph i y r).Reachable j1 j2 :=
    not_reachable_of_far i y hr (lt_of_le_of_lt hqr hsep)
  have hdisj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    rw [hC1, Finset.mem_filter] at h1
    rw [hC2, Finset.mem_filter] at h2
    exact hnot (h1.2.trans h2.2.symm)
  have hunion : C1 ∪ C2 ⊆ Sset := by
    intro s hs
    rcases Finset.mem_union.1 hs with h | h
    · rw [hC1, Finset.mem_filter] at h
      exact hsub (hne c1) h.2
    · rw [hC2, Finset.mem_filter] at h
      exact hsub (hne c2) h.2
  have hcard : C1.card + C2.card < 2 * T := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact lt_of_le_of_lt (Finset.card_le_card hunion) hT
  have hor : C1.card < T ∨ C2.card < T := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    omega
  rcases hor with h | h
  · rw [hC1] at h
    exact cover_component c Ξ hji y hr hqr h45 hx0i hx0j hfar a1 c1 d1 h
  · rw [hC2] at h
    exact cover_component c Ξ hji y hr hqr h45 hx0i hx0j hfar a2 c2 d2 h

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Rec.Induct ====================

section

/-!
# The prefix induction: one level

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 5.11 (pp. 45-47) and Section 7.4 (Fact 17).
`LevelBound c x0 i T e` is the statement of the induction at level `i`: for every algorithm
with fewer than `T` nonzero queries to `V_i` (coefficients `Ξ − shift`), the probability that
the output passes the gate of level `i` and is far from `x0` is at most `e`.

* `level_base`: at any level, with fewer than two nonzero queries, the bound is the
  exceptional probability `ζ` of Fact 14 (an active pair needs two distinct nonzero queries).
* `level_step`: from level `i − 1` with `T` to level `i` with `2T`, the error becomes
  `ζ + 2^Q (e + δ)`: outside the exceptional event of Fact 14 a candidate witnesses the run
  (`cover`); for each candidate the witnessing event is contained in the terminal event of the
  shared model, the shared and the independent model differ by `δ`, and in the independent
  model the terminal point is the output of an algorithm with fewer than `T` nonzero queries
  to `V_{i−1}`.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate SampQueryLB.Dev.Mass
  SampQueryLB.Dev.Gauss

variable {n : ℕ}

/-! ## Reordering product measures -/

section Reorder

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma map_prod_rotate (μa : Measure α) (μb : Measure β) (μc : Measure γ) [SFinite μa]
    [SFinite μb] [SFinite μc] :
    (μa.prod (μb.prod μc)).map (fun p : α × β × γ => (p.2.1, (p.1, p.2.2))) =
      μb.prod (μa.prod μc) := by
  have h1 := (measurePreserving_prodAssoc μa μb μc).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap (id : γ → γ)) ((μa.prod μb).prod μc)
      ((μb.prod μa).prod μc) :=
    (Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod (MeasurePreserving.id μc)
  have h3 := measurePreserving_prodAssoc μb μa μc
  have h := (h3.comp (h2.comp h1)).map_eq
  exact h

lemma map_prod_reverse (μa : Measure α) (μb : Measure β) (μc : Measure γ) [SFinite μa]
    [SFinite μb] [SFinite μc] :
    ((μa.prod μb).prod μc).map (fun p : (α × β) × γ => ((p.2, p.1.2), p.1.1)) =
      (μc.prod μb).prod μa := by
  have h1 := measurePreserving_prodAssoc μa μb μc
  have h2 : MeasurePreserving Prod.swap (μa.prod (μb.prod μc)) ((μb.prod μc).prod μa) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (Prod.map Prod.swap (id : α → α)) ((μb.prod μc).prod μa)
      ((μc.prod μb).prod μa) :=
    (Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μa)
  have h := (h3.comp (h2.comp h1)).map_eq
  exact h

end Reorder

/-! ## The statement of the induction -/

/-- **Fact 17 at level `i`**: fewer than `T` nonzero queries, error `e`. -/
def LevelBound (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (T : ℕ) (e : ℝ) : Prop :=
  ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
    [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → q < QQ n → ∀ (A : FieldAlg n O q)
    (Sset : Finset (Fin q)), Sset.card < T → (∀ k, k ∉ Sset → ∀ z, A.query k z = 0) →
    ((mu n).prod μO) {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) x0} ≤
      ENNReal.ofReal e

/-- **Fact 14 at level `i`** with exceptional probability `ζ`, for every algorithm. -/
def PairBound (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (ζ : ℝ) : Prop :=
  ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
    [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → q < QQ n → ∀ (A : FieldAlg n O q),
    ((mu n).prod μO) {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) x0 ∧
      ¬ ActivePair c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)} ≤ ENNReal.ofReal ζ

/-- **The decoupling of the candidate simulations** of level `i` with radius `r`. -/
def DecoupBound (c : Consts) (x0 : Point (dn n)) (i : Lvl n) (r δ : ℝ) : Prop :=
  ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
    [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → q < QQ n → ∀ (A : FieldAlg n O q)
    (K : Cand n q), K.lev = i → K.rad = r →
    ∀ s : Set ((O × Coef n) × Rec q (fun _ => MM n)), MeasurableSet s →
      (K.proc A c x0).shLaw (μO.prod (mu n)) s ≤
        (K.proc A c x0).indLaw (μO.prod (mu n)) s + ENNReal.ofReal δ

/-! ## The base of the induction -/

/-- With fewer than two nonzero queries there is no active pair. -/
theorem level_base (c : Consts) {x0 : Point (dn n)} {i : Lvl n} {ζ : ℝ}
    (hpair : PairBound c x0 i ζ) : LevelBound c x0 i 2 ζ := by
  intro O _ _ μO _ q hq1 hqQ A Sset hcard hsparse
  refine le_trans (measure_mono fun z hz => ?_) (hpair O μO q hq1 hqQ A)
  refine ⟨hz.1, hz.2, ?_⟩
  rintro ⟨j1, j2, -, -, c1, c2, -, -, hsep⟩
  have hmem : ∀ {ja : Fin q}, 0 < Ccut i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) *
      Ccut i (A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2 ja) → ja ∈ Sset := by
    intro ja hca
    by_contra hns
    have h0 : A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2 ja = 0 := hsparse ja hns _
    rw [h0, Ccut_zero, mul_zero] at hca
    exact lt_irrefl _ hca
  have heq : j1 = j2 := Finset.card_le_one.1 (by omega) j1 (hmem c1) j2 (hmem c2)
  rw [heq, dproj_self] at hsep
  have hpos : (0 : ℝ) < ((QQ n : ℝ) ^ 32)⁻¹ := by
    have := QQ_pos n
    positivity
  exact lt_irrefl _ (lt_trans hpos hsep)

/-! ## One candidate -/

section Candidate

variable {O : Type} [MeasurableSpace O] {q : ℕ}

/-- The event that the candidate `K` witnesses the run of `A`. -/
def witSet (c : Consts) (x0 : Point (dn n)) (j : Lvl n) (A : FieldAlg n O q) (K : Cand n q) :
    Set (Coef n × O) :=
  {z | (∀ s ∈ K.S, gateProd c (z.1 - shift c x0) K.lev
        (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 s) = 0) ∧
      ¬ K.failed (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2) K.τ ∧
      0 < gate c (z.1 - shift c x0) j
        (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 K.τ) ∧
      rhoStar n ≤ dproj j (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 K.τ) x0}

lemma measurableSet_witSet (c : Consts) (x0 : Point (dn n)) (j : Lvl n) (A : FieldAlg n O q)
    (K : Cand n q) : MeasurableSet (witSet c x0 j A K) := by
  have hrep := measurable_reply_prefix (n := n) c x0 ((K.lev : ℕ) + 1)
  have hy : ∀ t : Fin q, Measurable fun z : Coef n × O =>
      A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 t := fun t =>
    measurable_queries A (f := fun Ξ : Coef n => Vpre c (Ξ - shift c x0) ((K.lev : ℕ) + 1)) hrep t
  have hΞ : Measurable fun z : Coef n × O => z.1 - shift c x0 :=
    measurable_fst.sub measurable_const
  have hgp : ∀ t : Fin q, Measurable fun z : Coef n × O =>
      gateProd c (z.1 - shift c x0) K.lev
        (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 t) := by
    intro t
    have h := (contDiff_gateProd_joint (n := n) c K.lev).continuous.measurable.comp
      (hΞ.prodMk (hy t))
    exact h
  have hgate : Measurable fun z : Coef n × O =>
      gate c (z.1 - shift c x0) j
        (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 K.τ) := by
    have h := (contDiff_gate_joint (n := n) c j).continuous.measurable.comp
      (hΞ.prodMk (hy K.τ))
    exact h
  have hpsi := measurable_psi (n := n) j
  have hdp : Measurable fun z : Coef n × O =>
      dproj j (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 K.τ) x0 := by
    unfold dproj
    exact ((hpsi.comp (hy K.τ)).sub measurable_const).norm.min
      ((hpsi.comp (hy K.τ)).add measurable_const).norm
  have h1 : MeasurableSet {z : Coef n × O | ∀ s ∈ K.S, gateProd c (z.1 - shift c x0) K.lev
      (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 s) = 0} := by
    have e : {z : Coef n × O | ∀ s ∈ K.S, gateProd c (z.1 - shift c x0) K.lev
        (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 s) = 0} =
        Set.iInter fun s : Fin q => Set.iInter fun (_ : s ∈ K.S) =>
          {z : Coef n × O | gateProd c (z.1 - shift c x0) K.lev
            (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2 s) = 0} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hgp s) measurable_const
  have h2 : MeasurableSet {z : Coef n × O |
      K.failed (A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2) K.τ} :=
    K.measurableSet_failed
      (fun (z : Coef n × O) => A.queries (Vpre c (z.1 - shift c x0) ((K.lev : ℕ) + 1)) z.2)
      hy K.τ
  exact h1.inter (h2.compl.inter
    ((measurableSet_lt measurable_const hgate).inter (measurableSet_le measurable_const hdp)))

/-- The transcript of the shared model as a function of the seed and the coefficients. -/
lemma measurable_shMap (c : Consts) (x0 : Point (dn n)) (A : FieldAlg n O q) (K : Cand n q) :
    Measurable fun p : (O × Coef n) × Coef n =>
      ((p.1, (K.proc A c x0).record p.1 p.2 p.2) :
        (O × Coef n) × Rec q (fun _ => MM n)) := by
  have h := (measurable_record (K.proc A c x0)).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd) :
      Measurable fun p : (O × Coef n) × Coef n => ((p.1, p.2, p.2) : (O × Coef n) × Coef n × Coef n))
  exact measurable_fst.prodMk h

lemma measurable_indMap (c : Consts) (x0 : Point (dn n)) (A : FieldAlg n O q) (K : Cand n q) :
    Measurable fun p : (O × Coef n) × Coef n × Coef n =>
      ((p.1, (K.proc A c x0).record p.1 p.2.1 p.2.2) :
        (O × Coef n) × Rec q (fun _ => MM n)) :=
  measurable_fst.prodMk (measurable_record (K.proc A c x0))

/-- **One candidate.** The probability that the candidate witnesses the run is at most the
bound of the preceding level plus the decoupling error. -/
theorem cand_bound (c : Consts) {x0 : Point (dn n)} {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ))
    {T : ℕ} {e δ r : ℝ} (hprev : LevelBound c x0 j T e) (hdec : DecoupBound c x0 i r δ)
    (h3 : ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
      Vpre c Ξ ((i : ℕ) + 1) x = Vpre c Ξ i x ∧
        gradient (Vpre c Ξ ((i : ℕ) + 1)) x = gradient (Vpre c Ξ i) x)
    [StandardBorelSpace O] (μO : Measure O) [IsProbabilityMeasure μO] (hq1 : 1 ≤ q)
    (hqQ : q < QQ n) (A : FieldAlg n O q) (K : Cand n q) (hlev : K.lev = i) (hrad : K.rad = r)
    (hcard : K.S.card < T) :
    ((mu n).prod μO) (witSet c x0 j A K) ≤ ENNReal.ofReal e + ENNReal.ofReal δ := by
  have := isProbabilityMeasure_mu n
  have hji' : j < K.lev := by
    rw [hlev, Fin.lt_def]
    omega
  have h3' : ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ K.lev x = 0 →
      Vpre c Ξ ((K.lev : ℕ) + 1) x = Vpre c Ξ K.lev x ∧
        gradient (Vpre c Ξ ((K.lev : ℕ) + 1)) x = gradient (Vpre c Ξ K.lev) x := by
    rw [hlev]
    exact h3
  obtain ⟨TK, hTK⟩ : ∃ TK : Set ((O × Coef n) × Rec q (fun _ => MM n)),
      TK = K.termSet A c x0 j := ⟨_, rfl⟩
  have hTKm : MeasurableSet TK := by
    rw [hTK]
    exact K.measurableSet_termSet A c x0 j
  have hW := measurableSet_witSet c x0 j A K
  -- the shared model
  have hglue : Measurable fun p : (O × Coef n) × Coef n =>
      ((glue K.lev (p.2, p.1.2), p.1.1) : Coef n × O) :=
    ((measurable_glue K.lev).comp (measurable_snd.prodMk measurable_fst.snd)).prodMk
      measurable_fst.fst
  have hmapsh : ((μO.prod (mu n)).prod (mu n)).map
      (fun p : (O × Coef n) × Coef n => ((glue K.lev (p.2, p.1.2), p.1.1) : Coef n × O)) =
      (mu n).prod μO := by
    have hrev := map_prod_reverse μO (mu n) (mu n)
    have hgl : Measurable (Prod.map (glue (n := n) K.lev) (id : O → O)) :=
      (measurable_glue K.lev).prodMap measurable_id
    have hrevm : Measurable fun p : (O × Coef n) × Coef n =>
        (((p.2, p.1.2), p.1.1) : (Coef n × Coef n) × O) :=
      (measurable_snd.prodMk measurable_fst.snd).prodMk measurable_fst.fst
    have hcomp : (fun p : (O × Coef n) × Coef n =>
        ((glue K.lev (p.2, p.1.2), p.1.1) : Coef n × O)) =
        Prod.map (glue (n := n) K.lev) (id : O → O) ∘
          fun p : (O × Coef n) × Coef n => (((p.2, p.1.2), p.1.1) : (Coef n × Coef n) × O) :=
      rfl
    rw [hcomp, ← Measure.map_map hgl hrevm, hrev,
      ← Measure.map_prod_map ((mu n).prod (mu n)) μO (measurable_glue K.lev) measurable_id,
      map_glue, Measure.map_id]
  have hsh : ((mu n).prod μO) (witSet c x0 j A K) ≤
      (K.proc A c x0).shLaw (μO.prod (mu n)) TK := by
    rw [← hmapsh, Measure.map_apply hglue hW]
    unfold MeasProcess.shLaw
    have hm := measurable_shMap c x0 A K
    have hmu : (stdGaussian (Coef n)) = mu n := rfl
    rw [hmu, Measure.map_apply hm hTKm]
    refine measure_mono fun p hp => ?_
    obtain ⟨hS, hnf, hg, hfar⟩ := hp
    have hpt := K.mPt_shared A c x0 h3' p.1 p.2 hS hnf
    show (p.1, (K.proc A c x0).record p.1 p.2 p.2) ∈ TK
    rw [hTK, K.record_eq, K.mem_termSet_mRec A c x0 hji', hpt]
    have hgate : gate c (p.2 - shift c x0) j = gate c (glue K.lev (p.2, p.1.2) - shift c x0) j :=
      gate_congr c fun k hk => by
        rw [PiLp.sub_apply, PiLp.sub_apply,
          glue_apply_low K.lev (p.2, p.1.2) (by rw [hk]; exact hji')]
    rw [hgate]
    exact ⟨hg, hfar⟩
  -- the decoupling
  have hdecK := hdec O μO q hq1 hqQ A K hlev hrad TK hTKm
  -- the independent model
  have hrot := map_prod_rotate (μO.prod (mu n)) (mu n) (mu n)
  have hrotm : Measurable fun p : (O × Coef n) × Coef n × Coef n =>
      ((p.2.1, (p.1, p.2.2)) : Coef n × ((O × Coef n) × Coef n)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hind : (K.proc A c x0).indLaw (μO.prod (mu n)) TK ≤ ENNReal.ofReal e := by
    have hIH := hprev ((O × Coef n) × Coef n) ((μO.prod (mu n)).prod (mu n)) q hq1 hqQ
      (K.subAlg A c x0) K.S hcard (fun k hk z => K.subAlg_query_of_not_mem A c x0 hk z)
    refine le_trans ?_ hIH
    unfold MeasProcess.indLaw
    have hm := measurable_indMap c x0 A K
    have hmu : (stdGaussian (Coef n)) = mu n := rfl
    rw [hmu, Measure.map_apply hm hTKm, ← hrot]
    refine le_trans (measure_mono fun p hp => ?_) (Measure.le_map_apply hrotm.aemeasurable _)
    have hp' : (p.1, K.mRec A c x0 p.1 p.2.1 p.2.2) ∈ K.termSet A c x0 j := by
      have h0 : (p.1, (K.proc A c x0).record p.1 p.2.1 p.2.2) ∈ TK := hp
      rw [hTK, K.record_eq] at h0
      exact h0
    rw [K.mem_termSet_mRec A c x0 hji'] at hp'
    have hout := K.subAlg_output A c x0 p.1 p.2.1 p.2.2
    have hlevj : ((j : ℕ) + 1) = (K.lev : ℕ) := by
      rw [hlev]
      exact hji
    show 0 < gate c (p.2.1 - shift c x0) j
        ((K.subAlg A c x0).output (Vpre c (p.2.1 - shift c x0) ((j : ℕ) + 1)) (p.1, p.2.2)) ∧
      rhoStar n ≤ dproj j
        ((K.subAlg A c x0).output (Vpre c (p.2.1 - shift c x0) ((j : ℕ) + 1)) (p.1, p.2.2)) x0
    rw [hlevj, hout]
    exact hp'
  calc ((mu n).prod μO) (witSet c x0 j A K)
      ≤ (K.proc A c x0).shLaw (μO.prod (mu n)) TK := hsh
    _ ≤ (K.proc A c x0).indLaw (μO.prod (mu n)) TK + ENNReal.ofReal δ := hdecK
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal δ := by gcongr

end Candidate

/-! ## The step of the induction -/

/-- The candidates: a terminal index and a set of earlier indices. -/
lemma card_cands_le (q T : ℕ) :
    (Finset.univ.filter fun p : Fin q × Finset (Fin q) =>
      (∀ s ∈ p.2, s < p.1) ∧ p.2.card < T).card ≤ 2 ^ q := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun p : Fin q × Finset (Fin q) =>
      (∀ s ∈ p.2, s < p.1) ∧ p.2.card < T)
    (t := (Finset.univ : Finset (Finset (Fin q))))
    (fun p : Fin q × Finset (Fin q) => insert p.1 p.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (by
      intro p hp p' hp' heq
      have hp1 : ∀ s ∈ p.2, s < p.1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2.1
      have hp1' : ∀ s ∈ p'.2, s < p'.1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).2.1
      have heq' : insert p.1 p.2 = insert p'.1 p'.2 := heq
      have hle : ∀ {a b : Fin q} {Sa Sb : Finset (Fin q)}, (∀ s ∈ Sb, s < b) →
          insert a Sa = insert b Sb → a ≤ b := by
        intro a b Sa Sb hb hins
        have ha : a ∈ insert b Sb := by
          rw [← hins]
          exact Finset.mem_insert_self a Sa
        rcases Finset.mem_insert.1 ha with h | h
        · exact le_of_eq h
        · exact (hb a h).le
      have hτ : p.1 = p'.1 := le_antisymm (hle hp1' heq') (hle hp1 heq'.symm)
      have hS : p.2 = p'.2 := by
        have e1 : (insert p.1 p.2).erase p.1 = p.2 :=
          Finset.erase_insert fun hmem => lt_irrefl _ (hp1 _ hmem)
        have e2 : (insert p'.1 p'.2).erase p'.1 = p'.2 :=
          Finset.erase_insert fun hmem => lt_irrefl _ (hp1' _ hmem)
        rw [← e1, ← e2, heq', hτ]
      exact Prod.ext hτ hS)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  exact h

/-- **The step of the induction.** -/
theorem level_step (c : Consts) (hn : 0 < n) {j i : Lvl n} (hji : (j : ℕ) + 1 = (i : ℕ))
    {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) {T : ℕ} {e ζ δ r : ℝ} (he : 0 ≤ e) (hζ : 0 ≤ ζ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hqr : (QQ n : ℝ) * r ≤ ((QQ n : ℝ) ^ 32)⁻¹)
    (hprev : LevelBound c x0 j T e) (hpair : PairBound c x0 i ζ)
    (hdec : DecoupBound c x0 i r δ)
    (h45 : ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ j x → Ccut j x = 1)
    (h3 : ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
      Vpre c Ξ ((i : ℕ) + 1) x = Vpre c Ξ i x ∧
        gradient (Vpre c Ξ ((i : ℕ) + 1)) x = gradient (Vpre c Ξ i) x) :
    LevelBound c x0 i (2 * T) (ζ + 2 ^ QQ n * (e + δ)) := by
  classical
  intro O _ _ μO _ q hq1 hqQ A Sset hcard hsparse
  have := isProbabilityMeasure_mu n
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin q × Finset (Fin q)),
      P = Finset.univ.filter fun p : Fin q × Finset (Fin q) =>
        (∀ s ∈ p.2, s < p.1) ∧ p.2.card < T := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Set (Coef n × O), N = {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) x0 ∧
      ¬ ActivePair c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)} := ⟨_, rfl⟩
  have hNle : ((mu n).prod μO) N ≤ ENNReal.ofReal ζ := by
    rw [hN]
    exact hpair O μO q hq1 hqQ A
  have hx0i : Ccut i x0 ≠ 0 := by
    rw [Ccut_eq_one_of_shell hn hx0 i]
    exact one_ne_zero
  have hx0j : Ccut j x0 ≠ 0 := by
    rw [Ccut_eq_one_of_shell hn hx0 j]
    exact one_ne_zero
  have hqr' : ((q : ℝ) - 1) * r ≤ ((QQ n : ℝ) ^ 32)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hr) hqr
    have : (q : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast hqQ.le
    linarith
  -- the covering
  have hcover : {z : Coef n × O |
      0 < gate c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) ∧
      rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) x0} ⊆
      N ∪ Set.iUnion fun p : Fin q × Finset (Fin q) => Set.iUnion fun (_ : p ∈ P) =>
        witSet c x0 j A ⟨i, r, p.1, p.2⟩ := by
    intro z hz
    by_cases hap : ActivePair c (z.1 - shift c x0) i
        (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)
        (A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2)
    · right
      obtain ⟨K, hlev, hrad, hSτ, hSc, hin, hnf, hg, hfar⟩ :=
        cover c (z.1 - shift c x0) hji
          (A.queries (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) hr hqr'
          (h45 (z.1 - shift c x0)) hx0i hx0j hz.2 hap hcard
          (fun k hk => hsparse k hk _)
      have hK : K = ⟨i, r, K.τ, K.S⟩ := by
        cases K
        simp only at hlev hrad
        rw [hlev, hrad]
      have hmemP : (K.τ, K.S) ∈ P := by
        rw [hP]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSτ, hSc⟩
      refine Set.mem_iUnion.2 ⟨(K.τ, K.S), Set.mem_iUnion.2 ⟨hmemP, ?_⟩⟩
      show z ∈ witSet c x0 j A ⟨i, r, K.τ, K.S⟩
      rw [← hK]
      unfold witSet
      rw [hlev]
      exact ⟨hin, hnf, hg, hfar⟩
    · left
      rw [hN]
      exact ⟨hz.1, hz.2, hap⟩
  have hcand : ∀ p ∈ P, ((mu n).prod μO) (witSet c x0 j A ⟨i, r, p.1, p.2⟩) ≤
      ENNReal.ofReal e + ENNReal.ofReal δ := by
    intro p hp
    rw [hP] at hp
    exact cand_bound c hji hprev hdec h3 μO hq1 hqQ A ⟨i, r, p.1, p.2⟩ rfl rfl
      (Finset.mem_filter.1 hp).2.2
  have hPcard : (P.card : ℝ≥0∞) ≤ 2 ^ QQ n := by
    have h1 : P.card ≤ 2 ^ q := by
      rw [hP]
      exact card_cands_le q T
    have h2 : (2 : ℕ) ^ q ≤ 2 ^ QQ n := Nat.pow_le_pow_right (by norm_num) hqQ.le
    have h3 : ((P.card : ℕ) : ℝ≥0∞) ≤ ((2 ^ QQ n : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h1.trans h2
    simpa using h3
  have hsum : ((mu n).prod μO) (Set.iUnion fun p : Fin q × Finset (Fin q) =>
      Set.iUnion fun (_ : p ∈ P) => witSet c x0 j A ⟨i, r, p.1, p.2⟩) ≤
      2 ^ QQ n * (ENNReal.ofReal e + ENNReal.ofReal δ) := by
    refine le_trans (measure_biUnion_finset_le P _) ?_
    refine le_trans (Finset.sum_le_card_nsmul P _ _ hcand) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_left hPcard _
  have hfin : ENNReal.ofReal ζ + 2 ^ QQ n * (ENNReal.ofReal e + ENNReal.ofReal δ) =
      ENNReal.ofReal (ζ + 2 ^ QQ n * (e + δ)) := by
    have h2 : (2 : ℝ≥0∞) ^ QQ n = ENNReal.ofReal ((2 : ℝ) ^ QQ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h2, ← ENNReal.ofReal_add he hδ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hζ (by positivity)]
  calc ((mu n).prod μO) {z : Coef n × O |
        0 < gate c (z.1 - shift c x0) i
          (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) ∧
        rhoStar n ≤ dproj i (A.output (Vpre c (z.1 - shift c x0) ((i : ℕ) + 1)) z.2) x0}
      ≤ ((mu n).prod μO) (N ∪ Set.iUnion fun p : Fin q × Finset (Fin q) =>
          Set.iUnion fun (_ : p ∈ P) => witSet c x0 j A ⟨i, r, p.1, p.2⟩) := measure_mono hcover
    _ ≤ ((mu n).prod μO) N + ((mu n).prod μO) (Set.iUnion fun p : Fin q × Finset (Fin q) =>
          Set.iUnion fun (_ : p ∈ P) => witSet c x0 j A ⟨i, r, p.1, p.2⟩) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ζ + 2 ^ QQ n * (ENNReal.ofReal e + ENNReal.ofReal δ) :=
        add_le_add hNle hsum
    _ = ENNReal.ofReal (ζ + 2 ^ QQ n * (e + δ)) := hfin

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Warm.Run ====================

section

/-!
# Measurability of the run of an algorithm

Zhou, Suzuki, arXiv:2611.05813, §2.2 (the warm-start model) and the last paragraph of the proof of
Lemma 7.2 (p. 62): the transcript and the output are obtained from the potential, the initial
point and the seed by one measurable map.

For a family of potentials `V θ` whose first-order replies `(V θ y, grad V θ y)` are jointly measurable
in `(θ, y)`, the history after `t` rounds, the number of queries, the output and the padded
transcript of a `WarmAlgorithm` are measurable functions of `(θ, x, ω)`.
-/

open MeasureTheory
open scoped ENNReal

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ}

/-! ## The number of queries and the output -/

lemma numQueries_eq_coe_iff (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (k : ℕ) :
    A.numQueries V x w = (k : ℕ∞) ↔ A.Stops V x w k ∧ ∀ j < k, ¬ A.Stops V x w j := by
  classical
  unfold WarmAlgorithm.numQueries
  by_cases h : ∃ t, A.Stops V x w t
  · rw [dif_pos h, Nat.cast_inj]
    exact Nat.find_eq_iff h
  · rw [dif_neg h]
    constructor
    · intro hc
      exact absurd hc (ENat.top_ne_coe k)
    · rintro ⟨hk, _⟩
      exact absurd ⟨k, hk⟩ h

lemma numQueries_eq_top_iff (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) :
    A.numQueries V x w = ⊤ ↔ ∀ t, ¬ A.Stops V x w t := by
  classical
  unfold WarmAlgorithm.numQueries
  by_cases h : ∃ t, A.Stops V x w t
  · rw [dif_pos h]
    constructor
    · intro hc
      exact absurd hc (ENat.coe_ne_top _)
    · intro hc
      obtain ⟨t, ht⟩ := h
      exact absurd ht (hc t)
  · rw [dif_neg h]
    exact ⟨fun _ t ht => h ⟨t, ht⟩, fun _ => rfl⟩

lemma output_of_numQueries (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    {k : ℕ} (h : A.numQueries V x w = (k : ℕ∞)) :
    A.output V x w = A.out k ((x, w), A.history V x w k) := by
  classical
  obtain ⟨hk, hmin⟩ := (numQueries_eq_coe_iff A V x w k).1 h
  have hex : ∃ t, A.Stops V x w t := ⟨k, hk⟩
  have hf : Nat.find hex = k := (Nat.find_eq_iff hex).2 ⟨hk, hmin⟩
  unfold WarmAlgorithm.output
  rw [dif_pos hex, hf]

lemma output_of_top (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (h : A.numQueries V x w = ⊤) : A.output V x w = 0 := by
  classical
  have hno : ¬ ∃ t, A.Stops V x w t := fun ⟨t, ht⟩ =>
    (numQueries_eq_top_iff A V x w).1 h t ht
  unfold WarmAlgorithm.output
  rw [dif_neg hno]

/-! ## A countable cover -/

lemma measurable_of_countable_cover {α β ι : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableSpace β] (f : α → β) (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ x, ∃ i, x ∈ E i) (g : ι → α → β) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, ∀ x ∈ E i, f x = g i x) : Measurable f := by
  intro S hS
  have h : f ⁻¹' S = Set.iUnion fun i => E i ∩ g i ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, by rw [← hfg i x hi]; exact hx⟩
    · rintro ⟨i, hi, hx⟩
      rw [hfg i x hi]
      exact hx
  rw [h]
  exact MeasurableSet.iUnion fun i => (hE i).inter (hg i hS)

/-! ## Measurable families of potentials -/

variable {Par : Type*} [MeasurableSpace Par]

/-- The first-order replies of the family are jointly measurable. -/
def MeasFamily (V : Par → Point d → ℝ) : Prop :=
  Measurable fun z : Par × Point d => firstOrderReply (V z.1) z.2

variable {V : Par → Point d → ℝ}

theorem measurable_history (A : WarmAlgorithm d) (hV : MeasFamily V) :
    ∀ t : ℕ, Measurable fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 t
  | 0 => by
      refine measurable_pi_iff.2 fun i => ?_
      exact i.elim0
  | t + 1 => by
      have ih := measurable_history A hV t
      have hpair : Measurable fun z : Par × Point d × ℝ =>
          ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
        (measurable_snd.fst.prodMk measurable_snd.snd).prodMk ih
      have hq : Measurable fun z : Par × Point d × ℝ =>
          A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
        (A.query_measurable t).comp hpair
      have hr : Measurable fun z : Par × Point d × ℝ =>
          firstOrderReply (V z.1) (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)) := by
        have h := hV.comp (measurable_fst.prodMk hq)
        exact h
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : (i : ℕ) < t
      · have h1 : (fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 (t + 1) i) =
            fun z => A.history (V z.1) z.2.1 z.2.2 t ⟨i, hi⟩ := by
          funext z
          show (if h : (i : ℕ) < t then A.history (V z.1) z.2.1 z.2.2 t ⟨i, h⟩
            else (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)))) = _
          rw [dif_pos hi]
        rw [h1]
        exact (measurable_pi_apply (⟨i, hi⟩ : Fin t)).comp ih
      · have h1 : (fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 (t + 1) i) =
            fun z => (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t))) := by
          funext z
          show (if h : (i : ℕ) < t then A.history (V z.1) z.2.1 z.2.2 t ⟨i, h⟩
            else (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)))) = _
          rw [dif_neg hi]
        rw [h1]
        exact hq.prodMk hr

lemma measurableSet_stops (A : WarmAlgorithm d) (hV : MeasFamily V) (t : ℕ) :
    MeasurableSet {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 t} := by
  have hpair : Measurable fun z : Par × Point d × ℝ =>
      ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
    (measurable_snd.fst.prodMk measurable_snd.snd).prodMk (measurable_history A hV t)
  exact hpair (A.stop_measurable t)

lemma measurableSet_numQueries_eq (A : WarmAlgorithm d) (hV : MeasFamily V) (N : ℕ∞) :
    MeasurableSet {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = N} := by
  induction N using ENat.recTopCoe with
  | top =>
    have h : {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = ⊤} =
        Set.iInter fun t : ℕ => {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 t}ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      exact numQueries_eq_top_iff A (V z.1) z.2.1 z.2.2
    rw [h]
    exact MeasurableSet.iInter fun t => (measurableSet_stops A hV t).compl
  | coe k =>
    have h : {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = (k : ℕ∞)} =
        {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 k} ∩
          Set.iInter fun j : ℕ => Set.iInter fun (_ : j < k) =>
            {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 j}ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact numQueries_eq_coe_iff A (V z.1) z.2.1 z.2.2 k
    rw [h]
    exact (measurableSet_stops A hV k).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_stops A hV j).compl)

theorem measurable_numQueries (A : WarmAlgorithm d) (hV : MeasFamily V) :
    Measurable fun z : Par × Point d × ℝ => A.numQueries (V z.1) z.2.1 z.2.2 :=
  measurable_to_countable' fun N => measurableSet_numQueries_eq A hV N

theorem measurable_output (A : WarmAlgorithm d) (hV : MeasFamily V) :
    Measurable fun z : Par × Point d × ℝ => A.output (V z.1) z.2.1 z.2.2 := by
  refine measurable_of_countable_cover _
    (fun N : ℕ∞ => {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = N})
    (fun N => measurableSet_numQueries_eq A hV N) (fun z => ⟨_, rfl⟩)
    (fun N z => if N = ⊤ then (0 : Point d)
      else A.out N.toNat ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 N.toNat))
    (fun N => ?_) (fun N z hz => ?_)
  · by_cases hN : N = ⊤
    · simp only [if_pos hN]
      exact measurable_const
    · simp only [if_neg hN]
      have hpair : Measurable fun z : Par × Point d × ℝ =>
          ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 N.toNat) :=
        (measurable_snd.fst.prodMk measurable_snd.snd).prodMk (measurable_history A hV N.toNat)
      exact (A.out_measurable N.toNat).comp hpair
  · have hz' : A.numQueries (V z.1) z.2.1 z.2.2 = N := hz
    by_cases hN : N = ⊤
    · simp only [if_pos hN]
      rw [hN] at hz'
      exact output_of_top A (V z.1) z.2.1 z.2.2 hz'
    · simp only [if_neg hN]
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hN
      rw [← hk] at hz' ⊢
      rw [ENat.toNat_coe]
      exact output_of_numQueries A (V z.1) z.2.1 z.2.2 hz'

theorem measurable_transcript (A : WarmAlgorithm d) (hV : MeasFamily V) (q : ℕ) :
    Measurable fun z : Par × Point d × ℝ => A.transcript (V z.1) z.2.1 z.2.2 q := by
  classical
  have hN := measurable_numQueries A hV
  have hH := measurable_history A hV q
  refine hN.prodMk (measurable_pi_iff.2 fun k => ?_)
  have hset : MeasurableSet {z : Par × Point d × ℝ |
      ((k : ℕ) : ℕ∞) < A.numQueries (V z.1) z.2.1 z.2.2} :=
    hN (MeasurableSpace.measurableSet_top (s := {N : ℕ∞ | ((k : ℕ) : ℕ∞) < N}))
  exact Measurable.ite hset ((measurable_pi_apply k).comp hH) measurable_const

end SampQueryLB.Dev.Warm

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC MeasureTheory

/-- The seed law is a probability measure. -/
lemma isProbabilityMeasure_seedLaw : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Rec.FromWarm ====================

section

/-!
# From a warm-start algorithm to an algorithm with a fixed number of queries

Zhou, Suzuki, arXiv:2611.05813, Section 7.4: an algorithm of the warm-start model with a fixed
initial point `x0` that stops after at most `q` queries is an algorithm making `q` first-order
queries (`toField`): the history is rebuilt from the replies (`histR`), the queries are those
of the given algorithm, and the output is taken at the first stopping round. On every potential
on which the given algorithm stops within `q` rounds the outputs agree (`toField_output`).
-/

open MeasureTheory OAI.LogConcaveSampling

namespace SampQueryLB.Dev.Rec

open SampQueryLB.WarmSLC SampQueryLB.Dev.Warm

variable {n q : ℕ}

/-- The reply of round `t`, zero after the last round. -/
noncomputable def rAt (r : Replies n q) (t : ℕ) : ℝ × Point (dn n) :=
  if h : t < q then r ⟨t, h⟩ else 0

lemma measurable_rAt (t : ℕ) : Measurable fun r : Replies n q => rAt r t := by
  by_cases h : t < q
  · have e : (fun r : Replies n q => rAt r t) = fun r => r ⟨t, h⟩ := funext fun r => dif_pos h
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun r : Replies n q => rAt r t) = fun _ => 0 := funext fun r => dif_neg h
    rw [e]
    exact measurable_const

/-- The history rebuilt from the replies. -/
noncomputable def histR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (w : ℝ)
    (r : Replies n q) : (t : ℕ) → Hist (dn n) t
  | 0 => fun i => i.elim0
  | t + 1 => fun i =>
      if h : (i : ℕ) < t then histR A x0 w r t ⟨i, h⟩
      else (A.query t ((x0, w), histR A x0 w r t), rAt r t)

lemma histR_succ_of_lt (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (w : ℝ) (r : Replies n q)
    (t : ℕ) (i : Fin (t + 1)) (h : (i : ℕ) < t) :
    histR A x0 w r (t + 1) i = histR A x0 w r t ⟨i, h⟩ := by
  show (if h : (i : ℕ) < t then histR A x0 w r t ⟨i, h⟩
    else (A.query t ((x0, w), histR A x0 w r t), rAt r t)) = _
  rw [dif_pos h]

lemma histR_succ_of_ge (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (w : ℝ) (r : Replies n q)
    (t : ℕ) (i : Fin (t + 1)) (h : ¬ (i : ℕ) < t) :
    histR A x0 w r (t + 1) i = (A.query t ((x0, w), histR A x0 w r t), rAt r t) := by
  show (if h : (i : ℕ) < t then histR A x0 w r t ⟨i, h⟩
    else (A.query t ((x0, w), histR A x0 w r t), rAt r t)) = _
  rw [dif_neg h]

lemma history_succ_of_lt (A : WarmAlgorithm (dn n)) (V : Point (dn n) → ℝ) (x0 : Point (dn n))
    (w : ℝ) (t : ℕ) (i : Fin (t + 1)) (h : (i : ℕ) < t) :
    A.history V x0 w (t + 1) i = A.history V x0 w t ⟨i, h⟩ := by
  show (if h : (i : ℕ) < t then A.history V x0 w t ⟨i, h⟩
    else (A.query t ((x0, w), A.history V x0 w t),
      firstOrderReply V (A.query t ((x0, w), A.history V x0 w t)))) = _
  rw [dif_pos h]

lemma history_succ_of_ge (A : WarmAlgorithm (dn n)) (V : Point (dn n) → ℝ) (x0 : Point (dn n))
    (w : ℝ) (t : ℕ) (i : Fin (t + 1)) (h : ¬ (i : ℕ) < t) :
    A.history V x0 w (t + 1) i = (A.query t ((x0, w), A.history V x0 w t),
      firstOrderReply V (A.query t ((x0, w), A.history V x0 w t))) := by
  show (if h : (i : ℕ) < t then A.history V x0 w t ⟨i, h⟩
    else (A.query t ((x0, w), A.history V x0 w t),
      firstOrderReply V (A.query t ((x0, w), A.history V x0 w t)))) = _
  rw [dif_neg h]

theorem measurable_histR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) :
    ∀ t : ℕ, Measurable fun z : ℝ × Replies n q => histR A x0 z.1 z.2 t
  | 0 => by
      refine measurable_pi_iff.2 fun i => ?_
      exact i.elim0
  | t + 1 => by
      have ih := measurable_histR A x0 t
      have hpair : Measurable fun z : ℝ × Replies n q =>
          (((x0, z.1), histR A x0 z.1 z.2 t) : (Point (dn n) × ℝ) × Hist (dn n) t) :=
        (measurable_const.prodMk measurable_fst).prodMk ih
      have hq : Measurable fun z : ℝ × Replies n q =>
          A.query t ((x0, z.1), histR A x0 z.1 z.2 t) := (A.query_measurable t).comp hpair
      have hr : Measurable fun z : ℝ × Replies n q => rAt z.2 t :=
        (measurable_rAt t).comp measurable_snd
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : (i : ℕ) < t
      · have h1 : (fun z : ℝ × Replies n q => histR A x0 z.1 z.2 (t + 1) i) =
            fun z => histR A x0 z.1 z.2 t ⟨i, hi⟩ :=
          funext fun z => histR_succ_of_lt A x0 z.1 z.2 t i hi
        rw [h1]
        exact (measurable_pi_apply (⟨i, hi⟩ : Fin t)).comp ih
      · have h1 : (fun z : ℝ × Replies n q => histR A x0 z.1 z.2 (t + 1) i) =
            fun z => (A.query t ((x0, z.1), histR A x0 z.1 z.2 t), rAt z.2 t) :=
          funext fun z => histR_succ_of_ge A x0 z.1 z.2 t i hi
        rw [h1]
        exact hq.prodMk hr

/-- The history of `t` rounds uses the replies of the first `t` rounds only. -/
lemma histR_congr (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (w : ℝ) {r r' : Replies n q} :
    ∀ t : ℕ, (∀ s : Fin q, (s : ℕ) < t → r s = r' s) → histR A x0 w r t = histR A x0 w r' t
  | 0 => fun _ => funext fun i => i.elim0
  | t + 1 => fun h => by
      have ih := histR_congr A x0 w t fun s hs => h s (Nat.lt_succ_of_lt hs)
      have hrt : rAt r t = rAt r' t := by
        unfold rAt
        by_cases ht : t < q
        · rw [dif_pos ht, dif_pos ht]
          exact h ⟨t, ht⟩ (Nat.lt_succ_self t)
        · rw [dif_neg ht, dif_neg ht]
      funext i
      by_cases hi : (i : ℕ) < t
      · rw [histR_succ_of_lt A x0 w r t i hi, histR_succ_of_lt A x0 w r' t i hi, ih]
      · rw [histR_succ_of_ge A x0 w r t i hi, histR_succ_of_ge A x0 w r' t i hi, ih, hrt]

/-- With the replies of the run on `V`, the rebuilt history is the history of the run. -/
lemma histR_eq_history (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (w : ℝ)
    (V : Point (dn n) → ℝ) {r : Replies n q}
    (hr : ∀ s : Fin q, r s = firstOrderReply V (A.query s ((x0, w), histR A x0 w r s))) :
    ∀ t : ℕ, t ≤ q → histR A x0 w r t = A.history V x0 w t
  | 0 => fun _ => funext fun i => i.elim0
  | t + 1 => fun ht => by
      have ih := histR_eq_history A x0 w V hr t (Nat.le_of_succ_le ht)
      have htq : t < q := ht
      funext i
      by_cases hi : (i : ℕ) < t
      · rw [histR_succ_of_lt A x0 w r t i hi, history_succ_of_lt A V x0 w t i hi, ih]
      · rw [histR_succ_of_ge A x0 w r t i hi, history_succ_of_ge A V x0 w t i hi]
        have e : rAt r t = firstOrderReply V (A.query t ((x0, w), histR A x0 w r t)) := by
          unfold rAt
          rw [dif_pos htq]
          exact hr ⟨t, htq⟩
        rw [e, ih]

/-! ## Stopping and the output -/

/-- The rebuilt run stops after `t` rounds. -/
def stopR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (t : ℕ) (z : ℝ × Replies n q) : Prop :=
  ((x0, z.1), histR A x0 z.1 z.2 t) ∈ A.stop t

lemma measurableSet_stopR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (t : ℕ) :
    MeasurableSet {z : ℝ × Replies n q | stopR A x0 t z} := by
  have hpair : Measurable fun z : ℝ × Replies n q =>
      (((x0, z.1), histR A x0 z.1 z.2 t) : (Point (dn n) × ℝ) × Hist (dn n) t) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_histR A x0 t)
  exact hpair (A.stop_measurable t)

open Classical in
/-- The output at the first stopping round among the first `q + 1`; the origin if there is
none. -/
noncomputable def outR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (q : ℕ)
    (z : ℝ × Replies n q) : Point (dn n) :=
  if h : ∃ t, t ≤ q ∧ stopR A x0 t z then
    A.out (Nat.find h) ((x0, z.1), histR A x0 z.1 z.2 (Nat.find h))
  else 0

lemma outR_of_first (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) {z : ℝ × Replies n q}
    {k : ℕ} (hk : k ≤ q) (hs : stopR A x0 k z) (hmin : ∀ j < k, ¬ stopR A x0 j z) :
    outR A x0 q z = A.out k ((x0, z.1), histR A x0 z.1 z.2 k) := by
  classical
  have hex : ∃ t, t ≤ q ∧ stopR A x0 t z := ⟨k, hk, hs⟩
  have hf : Nat.find hex = k :=
    (Nat.find_eq_iff hex).2 ⟨⟨hk, hs⟩, fun j hj h => hmin j hj h.2⟩
  unfold outR
  rw [dif_pos hex, hf]

lemma outR_of_none (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) {z : ℝ × Replies n q}
    (h : ∀ t, t ≤ q → ¬ stopR A x0 t z) : outR A x0 q z = 0 := by
  classical
  have hno : ¬ ∃ t, t ≤ q ∧ stopR A x0 t z := fun ⟨t, ht, hs⟩ => h t ht hs
  unfold outR
  rw [dif_neg hno]

theorem measurable_outR (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (q : ℕ) :
    Measurable (outR (n := n) A x0 q) := by
  classical
  refine measurable_of_countable_cover (outR (n := n) A x0 q)
    (fun k : ℕ => ({_z : ℝ × Replies n q | k ≤ q} ∩
        ({z : ℝ × Replies n q | stopR A x0 k z} ∩
          Set.iInter fun j : ℕ => Set.iInter fun (_ : j < k) =>
            {z : ℝ × Replies n q | stopR A x0 j z}ᶜ)) ∪
      ({_z : ℝ × Replies n q | q < k} ∩
        Set.iInter fun t : ℕ => Set.iInter fun (_ : t ≤ q) =>
          {z : ℝ × Replies n q | stopR A x0 t z}ᶜ))
    (fun k => ((MeasurableSet.const (k ≤ q)).inter ((measurableSet_stopR A x0 k).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (measurableSet_stopR A x0 j).compl))).union
      ((MeasurableSet.const (q < k)).inter
        (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
          (measurableSet_stopR A x0 t).compl)))
    ?_
    (fun k z => if k ≤ q then A.out k ((x0, z.1), histR A x0 z.1 z.2 k) else 0) ?_ ?_
  · intro z
    by_cases h : ∃ t, t ≤ q ∧ stopR A x0 t z
    · refine ⟨Nat.find h, Or.inl ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩⟩
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
      intro j hj hs
      exact Nat.find_min h hj ⟨le_trans hj.le (Nat.find_spec h).1, hs⟩
    · refine ⟨q + 1, Or.inr ⟨Nat.lt_succ_self q, ?_⟩⟩
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
      exact fun t ht hs => h ⟨t, ht, hs⟩
  · intro k
    by_cases hk : k ≤ q
    · have e : (fun z : ℝ × Replies n q =>
          if k ≤ q then A.out k ((x0, z.1), histR A x0 z.1 z.2 k) else 0) =
          fun z => A.out k ((x0, z.1), histR A x0 z.1 z.2 k) := funext fun z => if_pos hk
      rw [e]
      have hpair : Measurable fun z : ℝ × Replies n q =>
          (((x0, z.1), histR A x0 z.1 z.2 k) : (Point (dn n) × ℝ) × Hist (dn n) k) :=
        (measurable_const.prodMk measurable_fst).prodMk (measurable_histR A x0 k)
      exact (A.out_measurable k).comp hpair
    · have e : (fun z : ℝ × Replies n q =>
          if k ≤ q then A.out k ((x0, z.1), histR A x0 z.1 z.2 k) else 0) = fun _ => 0 :=
        funext fun z => if_neg hk
      rw [e]
      exact measurable_const
  · intro k z hz
    rcases hz with ⟨hk, hs, hmin⟩ | ⟨hk, hno⟩
    · have hk' : k ≤ q := hk
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq] at hmin
      show outR A x0 q z = if k ≤ q then A.out k ((x0, z.1), histR A x0 z.1 z.2 k) else 0
      rw [if_pos hk', outR_of_first A x0 hk' hs hmin]
    · have hk' : q < k := hk
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq] at hno
      show outR A x0 q z = if k ≤ q then A.out k ((x0, z.1), histR A x0 z.1 z.2 k) else 0
      rw [if_neg (not_le.2 hk'), outR_of_none A x0 hno]

/-! ## The algorithm -/

/-- The warm-start algorithm started at `x0`, as an algorithm making `q` first-order queries. -/
noncomputable def toField (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (q : ℕ) :
    FieldAlg n ℝ q where
  query := fun t z => A.query t ((x0, z.1), histR A x0 z.1 z.2 t)
  out := outR A x0 q
  query_measurable := fun t => by
    have hpair : Measurable fun z : ℝ × Replies n q =>
        (((x0, z.1), histR A x0 z.1 z.2 t) : (Point (dn n) × ℝ) × Hist (dn n) t) :=
      (measurable_const.prodMk measurable_fst).prodMk (measurable_histR A x0 t)
    exact (A.query_measurable t).comp hpair
  out_measurable := measurable_outR A x0 q
  query_nonanticipating := fun t w r r' h => by
    show A.query t ((x0, w), histR A x0 w r t) = A.query t ((x0, w), histR A x0 w r' t)
    rw [histR_congr A x0 w t fun s hs => h s (Fin.lt_def.2 hs)]

/-- **The outputs agree** on a potential on which the algorithm stops within `q` rounds. -/
theorem toField_output (A : WarmAlgorithm (dn n)) (x0 : Point (dn n)) (V : Point (dn n) → ℝ)
    (w : ℝ) {k : ℕ} (hk : A.numQueries V x0 w = (k : ℕ∞)) (hkq : k ≤ q) :
    (toField A x0 q).output V w = A.output V x0 w := by
  obtain ⟨r, hr⟩ : ∃ r : Replies n q, r = (toField A x0 q).replies V w := ⟨_, rfl⟩
  have hfix : ∀ s : Fin q,
      r s = firstOrderReply V (A.query s ((x0, w), histR A x0 w r s)) := by
    intro s
    rw [hr]
    exact replies_fixed (toField A x0 q) V w s
  have hH := histR_eq_history A x0 w V hfix
  obtain ⟨hstop, hmin⟩ := (numQueries_eq_coe_iff A V x0 w k).1 hk
  have hs' : stopR A x0 k (w, r) := by
    show ((x0, w), histR A x0 w r k) ∈ A.stop k
    rw [hH k hkq]
    exact hstop
  have hmin' : ∀ j < k, ¬ stopR A x0 j (w, r) := by
    intro j hj hs
    have h1 : ((x0, w), histR A x0 w r j) ∈ A.stop j := hs
    rw [hH j (le_trans hj.le hkq)] at h1
    exact hmin j hj h1
  rw [output_of_numQueries A V x0 w hk]
  show outR A x0 q (w, (toField A x0 q).replies V w) = _
  rw [← hr, outR_of_first A x0 hkq hs' hmin']
  show A.out k ((x0, w), histR A x0 w r k) = A.out k ((x0, w), A.history V x0 w k)
  rw [hH k hkq]

end SampQueryLB.Dev.Rec

end

-- ==================== P2M.SampQueryLB.Lemma73 ====================

section

/-!
# Lemma 7.3: the prefix lower bound with shifted coefficients

Zhou, Suzuki, arXiv:2611.05813, Lemma 7.3 (p. 57), proof in Section 7.4 (pp. 62-64, Facts
13-17): for `x0 ∈ R_n` and an algorithm started at `x0` that makes fewer than `Q` queries to
`V^{Ξ − b}`, `b = b_{x0}`, the probability that the output passes the last gate, has a nonzero
last block and is at projective distance at least `ρ_*` from `x0` is at most `n^{-10}`.

The induction over the levels is `levels` (errors `e_i`, budgets `2^{i+1}`), with

* Fact 14 at every level from Theorem 6 (`pairBound_of`);
* the decoupling of the candidate simulations from Corollary 5.6 and Lemma 5.9 (i)
  (`decoupBound_of`);
* the gate facts and the simulation maps from Lemma 4.5.

The algorithm of the warm-start model is turned into an algorithm with `Q − 1` queries
(`final_of_level`).
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Mass SampQueryLB.Dev.Warm
  SampQueryLB.Dev.Rec

variable {n : ℕ}

/-! ## The exceptional probability -/

lemma zetaP_pos {n : ℕ} (hn : n ≠ 0) : 0 < zetaP n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold zetaP
  positivity

lemma zetaP_lt_half {n : ℕ} (hn : n ≠ 0) : zetaP n < 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hQ := QQ_two_le (n := n)
  have h5 : (5 : ℝ) ≤ Real.exp ((QQ n : ℝ) ^ 2) := by
    have h := Real.add_one_le_exp ((QQ n : ℝ) ^ 2)
    nlinarith
  have he : Real.exp (-((QQ n : ℝ) ^ 2)) ≤ 1 / 5 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h5
  have hinv : ((n : ℝ) ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  have hinv0 : (0 : ℝ) ≤ ((n : ℝ) ^ 300)⁻¹ := by positivity
  calc zetaP n = Real.exp (-((QQ n : ℝ) ^ 2)) * ((n : ℝ) ^ 300)⁻¹ := rfl
    _ ≤ 1 / 5 * 1 := mul_le_mul he hinv hinv0 (by norm_num)
    _ < 1 / 2 := by norm_num

/-- The sequence of exceptional probabilities (the value at `n = 0` is immaterial). -/
noncomputable def zseq (n : ℕ) : ℝ := if n = 0 then 1 / 4 else zetaP n

lemma zseq_of_ne {n : ℕ} (hn : n ≠ 0) : zseq n = zetaP n := if_neg hn

lemma zseq_bounds : ∀ n, 0 < zseq n ∧ zseq n < 1 / 2 := by
  intro n
  by_cases hn : n = 0
  · unfold zseq
    rw [if_pos hn]
    constructor <;> norm_num
  · rw [zseq_of_ne hn]
    exact ⟨zetaP_pos hn, zetaP_lt_half hn⟩

lemma zseq_growth : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log (1 / zseq n) ≤ (n : ℝ) ^ ε := by
  intro ε hε
  filter_upwards [eventually_mul_log_le_QQ 300, eventually_QQ_pow_le 3 hε,
    eventually_ge_atTop 1] with n h1 h2 hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hQ := QQ_two_le (n := n)
  rw [zseq_of_ne hn0]
  have hlog : Real.log (1 / zetaP n) = (QQ n : ℝ) ^ 2 + 300 * Real.log n := by
    unfold zetaP
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  have h3 : (QQ n : ℝ) ^ 2 + (QQ n : ℝ) ≤ (QQ n : ℝ) ^ 3 := by nlinarith [sq_nonneg (QQ n : ℝ)]
  linarith

lemma rP_pos (n : ℕ) : 0 < rP n := by
  have hQ := QQ_two_le (n := n)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hK : (0 : ℝ) < KK n := by
    rw [KK_cast]
    positivity
  unfold rP
  apply Real.sqrt_pos.2
  have h1 : (0 : ℝ) < (QQ n : ℝ) ^ 2 + Real.log n := by positivity
  positivity

/-! ## Fact 14 from Theorem 6 -/

theorem pairBound_of (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) (hQ : 4 ≤ QQ n)
    (h45 : ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ i x →
      Ccut i x = 1 ∧ ∀ p : Deg n, |energy Ξ i p x + beta c n i| < epsG * beta c n i)
    (D : SimData c i) {ζ : ℝ}
    (h6 : ∀ (q : ℕ), 1 ≤ q → q < QQ n → ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O]
      (μO : Measure O) [IsProbabilityMeasure μO] (A : FieldAlg n O q),
      ∃ B : Fin q → O × Replies n q → ℝ,
        ((mu n).prod μO) {z | ¬ ∀ p : Deg n,
          |energy z.1 i p (A.output (field z.1 i) z.2) -
            (p.1 : ℝ) * ∑ t : Fin q, B t (z.2, A.replies (field z.1 i) z.2) *
              Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
                (p.1 - 1)| ≤ beta c n i / 20} ≤ ENNReal.ofReal ζ) :
    PairBound c x0 i ζ := by
  intro O _ _ μO _ q hq1 hqQ A
  have := isProbabilityMeasure_mu n
  obtain ⟨B, hB⟩ := h6 q hq1 hqQ (O × Coef n) (μO.prod (mu n))
    (simAlg (activeAlg c x0 i D A) (shiftTrans c x0 i (O × Coef n)))
  exact prefixFact c hn hβ hx0 hQ hq1 hqQ.le h45 D μO A le_rfl B hB

/-! ## The decoupling from Corollary 5.6 -/

lemma MM_eq (n : ℕ) : MM n = (hh n + 1) * (degs n).card * (dn n + 1) := by
  unfold MM
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe]

lemma mul_MM_le {q : ℕ} (hq : q ≤ QQ n) : q * MM n ≤ MP n := by
  rw [MM_eq]
  unfold MP
  have h1 : q * ((hh n + 1) * (degs n).card * (dn n + 1)) ≤
      QQ n * ((hh n + 1) * (degs n).card * (dn n + 1)) := Nat.mul_le_mul_right _ hq
  have h2 : QQ n * ((hh n + 1) * (degs n).card * (dn n + 1)) =
      (degs n).card * (QQ n * (hh n + 1) * (dn n + 1)) := by ring
  have h3 : (degs n).card * (QQ n * (hh n + 1) * (dn n + 1)) ≤
      (degs n).card * (QQ n * (hh n + 1) * (dn n + 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

theorem decoupBound_of (c : Consts) (x0 : Point (dn n)) (i : Lvl n)
    (h59 : 2 * (QQ n + 1) ^ 2 ≤ KK n ∧
      2 * ((QQ n : ℝ) + 1) * Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2))) ≤
        zetaP n ∧ zetaP n < 1 / 2)
    (h56 : ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r →
      ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
        [IsProbabilityMeasure μO] (q : ℕ), 1 ≤ q → ∀ (m : Fin q → ℕ)
        (P : MeasProcess (Coef n) O q m) (pt : Fin q → O × Rec q m → Point (dn n)),
        (∀ k, Measurable (pt k)) →
        (∀ k w (z z' : Rec q m), (∀ j, j < k → z j = z' j) → pt k (w, z) = pt k (w, z')) →
        (∀ k w z b, P.batch k (w, z) b = 0 ∨
          ∃ (j : Lvl n) (p : Deg n), j < i ∧
            (P.batch k (w, z) b = feat j p (pt k (w, z)) ∨
              ∃ v : Point (dn n), P.batch k (w, z) b = fderiv ℝ (feat j p) (pt k (w, z)) v)) →
        (∀ w z, (Finset.univ.filter fun k => P.label k (w, z) = true).card ≤ s ∧
          (Finset.univ.filter fun k => P.label k (w, z) = false).card ≤ t) →
        (∀ w z k l, P.label k (w, z) = true → P.label l (w, z) = false →
          0 < Ccut i (pt k (w, z)) * Ccut i (pt l (w, z)) →
          r ≤ ‖psi i (pt k (w, z)) - psi i (pt l (w, z))‖ ∧
            r ≤ ‖psi i (pt k (w, z)) + psi i (pt l (w, z))‖) →
        2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) < 1 / 2 →
        ∀ (β : Type) [MeasurableSpace β] (f : O × Rec q m → β), Measurable f →
          TVAtMost ((P.shLaw μO).map f) ((P.indLaw μO).map f)
            (3 / 2 * (2 * Real.sqrt ((s : ℝ) * t) *
              Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t)))) * ∑ k, (m k : ℝ))) :
    DecoupBound c x0 i (rP n) (deltaP n) := by
  intro O _ _ μO _ q hq1 hqQ A K hlev hrad S hS
  have := isProbabilityMeasure_mu n
  subst hlev
  obtain ⟨hK, hexp, hz⟩ := h59
  have hr : 0 < rP n := rP_pos n
  have hcast : (((QQ n + 1 : ℕ) : ℝ)) = (QQ n : ℝ) + 1 := by push_cast; ring
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * Real.sqrt ((((QQ n + 1 : ℕ) : ℝ)) * ((QQ n + 1 : ℕ) : ℝ)) *
      Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n + 1 : ℕ) : ℝ) * ((QQ n + 1 : ℕ) : ℝ)))) :=
    ⟨_, rfl⟩
  have hXeq : X = 2 * ((QQ n : ℝ) + 1) *
      Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2))) := by
    have hQ0 : (0 : ℝ) ≤ (QQ n : ℝ) + 1 := by positivity
    rw [hX, hcast, Real.sqrt_mul_self hQ0]
    have e : 4 * ((QQ n : ℝ) + 1) * ((QQ n : ℝ) + 1) = 4 * ((QQ n : ℝ) + 1) ^ 2 := by ring
    rw [e]
  have hXle : X ≤ zetaP n := by
    rw [hXeq]
    exact hexp
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hKK : 2 * (QQ n + 1) * (QQ n + 1) ≤ KK n := by
    have e : 2 * (QQ n + 1) * (QQ n + 1) = 2 * (QQ n + 1) ^ 2 := by ring
    rw [e]
    exact hK
  have hcardle : ∀ (b : Bool) (w : O × Coef n) (z : Rec q (fun _ => MM n)),
      (Finset.univ.filter fun k : Fin q => (K.proc A c x0).label k (w, z) = b).card ≤
        QQ n + 1 := by
    intro b w z
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hTV := h56 (QQ n + 1) (QQ n + 1) (by omega) (by omega) hKK (rP n) hr (O × Coef n)
    (μO.prod (mu n)) q hq1 (fun _ => MM n) (K.proc A c x0)
    (fun k wz => K.pPt A c x0 wz.1 wz.2 k)
    (fun k => K.measurable_pPt A c x0 k)
    (fun k w z z' h => K.pPt_agree A c x0 w k h)
    (fun k w z b => K.proc_batch_form A c x0 k w z b)
    (fun w z => ⟨hcardle true w z, hcardle false w z⟩)
    (fun w z k l hk hl hpos => by
      have h := K.proc_sep A c x0 w z hk hl hpos
      rw [hrad] at h
      exact h)
    (by
      rw [← hX]
      exact lt_of_le_of_lt hXle hz)
    ((O × Coef n) × Rec q (fun _ => MM n)) id measurable_id
  rw [← hX, Measure.map_id, Measure.map_id] at hTV
  have h1 := hTV S hS
  have hsum : (∑ _k : Fin q, ((MM n : ℕ) : ℝ)) = (q : ℝ) * (MM n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hqM : (q : ℝ) * (MM n : ℝ) ≤ (MP n : ℝ) := by
    exact_mod_cast mul_MM_le (n := n) hqQ.le
  have hε : 3 / 2 * X * ∑ _k : Fin q, ((MM n : ℕ) : ℝ) ≤ deltaP n := by
    rw [hsum]
    unfold deltaP
    have hqM0 : (0 : ℝ) ≤ (q : ℝ) * (MM n : ℝ) := by positivity
    have hz0 : 0 ≤ zetaP n := le_trans hX0 hXle
    calc 3 / 2 * X * ((q : ℝ) * (MM n : ℝ)) ≤ 3 / 2 * zetaP n * ((q : ℝ) * (MM n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hqM0
          linarith
      _ ≤ 3 / 2 * zetaP n * (MP n : ℝ) := by
          refine mul_le_mul_of_nonneg_left hqM ?_
          positivity
  have hsh : IsFiniteMeasure ((K.proc A c x0).shLaw (μO.prod (mu n))) := by
    unfold MeasProcess.shLaw
    infer_instance
  have hind : IsFiniteMeasure ((K.proc A c x0).indLaw (μO.prod (mu n))) := by
    unfold MeasProcess.indLaw
    infer_instance
  have h2 : ((K.proc A c x0).shLaw (μO.prod (mu n))).real S ≤
      ((K.proc A c x0).indLaw (μO.prod (mu n))).real S + deltaP n := by
    have h3 := (abs_le.1 h1).2
    linarith
  have hδ0 : 0 ≤ deltaP n := deltaP_nonneg n
  calc (K.proc A c x0).shLaw (μO.prod (mu n)) S
      = ENNReal.ofReal (((K.proc A c x0).shLaw (μO.prod (mu n))).real S) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (((K.proc A c x0).indLaw (μO.prod (mu n))).real S + deltaP n) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (((K.proc A c x0).indLaw (μO.prod (mu n))).real S) +
          ENNReal.ofReal (deltaP n) := ENNReal.ofReal_add measureReal_nonneg hδ0
    _ = (K.proc A c x0).indLaw (μO.prod (mu n)) S + ENNReal.ofReal (deltaP n) := by
        rw [ofReal_measureReal (measure_ne_top _ _)]

/-! ## All levels -/

theorem levels (c : Consts) (hn : 0 < n) {x0 : Point (dn n)} (hx0 : x0 ∈ shell n) {r : ℝ}
    (hr : 0 ≤ r) (hqr : (QQ n : ℝ) * r ≤ ((QQ n : ℝ) ^ 32)⁻¹)
    (hpair : ∀ i : Lvl n, PairBound c x0 i (zetaP n))
    (hdec : ∀ i : Lvl n, DecoupBound c x0 i r (deltaP n))
    (h45 : ∀ (j : Lvl n) (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ j x → Ccut j x = 1)
    (h3 : ∀ (i : Lvl n) (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
      Vpre c Ξ ((i : ℕ) + 1) x = Vpre c Ξ i x ∧
        gradient (Vpre c Ξ ((i : ℕ) + 1)) x = gradient (Vpre c Ξ i) x) :
    ∀ (k : ℕ) (hk : k < hh n + 1), LevelBound c x0 ⟨k, hk⟩ (2 ^ (k + 1)) (eR n k)
  | 0, hk => by
      have h := level_base c (hpair ⟨0, hk⟩)
      exact h
  | k + 1, hk => by
      have ih := levels c hn hx0 hr hqr hpair hdec h45 h3 k (Nat.lt_of_succ_lt hk)
      have h := level_step c hn (j := ⟨k, Nat.lt_of_succ_lt hk⟩) (i := ⟨k + 1, hk⟩) rfl hx0
        (eR_nonneg n k) (zetaP_nonneg n) (deltaP_nonneg n) hr hqr ih (hpair _) (hdec _)
        (h45 _) (h3 _)
      have e : 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by ring
      rw [e] at h
      exact h

/-! ## The algorithm of the warm-start model -/

theorem final_of_level (c : Consts) (hQ : 4 ≤ QQ n) {x0 : Point (dn n)} {e : ℝ}
    (hlast : LevelBound c x0 (lastLvl n) (2 ^ (hh n + 1)) e) (A : WarmAlgorithm (dn n))
    (hA : ∀ (Ξ : Coef n) (w : ℝ), A.numQueries (Vhard c Ξ) x0 w < QQ n) :
    ((mu n).prod seedLaw)
        {z | 0 < gate c (z.1 - shift c x0) (lastLvl n)
              (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) ∧
          blk (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) (lastLvl n) ≠ 0 ∧
          rhoStar n ≤ dproj (lastLvl n) (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) x0} ≤
      ENNReal.ofReal e := by
  have hs := isProbabilityMeasure_seedLaw
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q + 1 = QQ n := ⟨QQ n - 1, by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ : q < QQ n := by omega
  have hcard : (Finset.univ : Finset (Fin q)).card < 2 ^ (hh n + 1) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hqQ
  have h := hlast ℝ seedLaw q hq1 hqQ (toField A x0 q) Finset.univ hcard
    (fun k hk => absurd (Finset.mem_univ k) hk)
  refine le_trans (measure_mono fun z hz => ?_) h
  obtain ⟨hg, -, hfar⟩ := hz
  have hout : (toField A x0 q).output (Vhard c (z.1 - shift c x0)) z.2 =
      A.output (Vhard c (z.1 - shift c x0)) x0 z.2 := by
    have hlt := hA (z.1 - shift c x0) z.2
    have hne : A.numQueries (Vhard c (z.1 - shift c x0)) x0 z.2 ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, A.numQueries (Vhard c (z.1 - shift c x0)) x0 z.2 = (k : ℕ∞) :=
      ⟨_, (ENat.coe_toNat hne).symm⟩
    rw [hk] at hlt
    have hkq : k ≤ q := by
      have h1 : k < QQ n := by exact_mod_cast hlt
      omega
    exact toField_output A x0 _ z.2 hk hkq
  have e1 : Vpre c (z.1 - shift c x0) (((lastLvl n : Lvl n) : ℕ) + 1) =
      Vhard c (z.1 - shift c x0) := rfl
  show 0 < gate c (z.1 - shift c x0) (lastLvl n)
      ((toField A x0 q).output
        (Vpre c (z.1 - shift c x0) (((lastLvl n : Lvl n) : ℕ) + 1)) z.2) ∧
    rhoStar n ≤ dproj (lastLvl n) ((toField A x0 q).output
      (Vpre c (z.1 - shift c x0) (((lastLvl n : Lvl n) : ℕ) + 1)) z.2) x0
  rw [e1, hout]
  exact ⟨hg, hfar⟩

/-! ## Lemma 7.3 -/

theorem lemma_7_3_main :
    ForChosenConstants fun c => ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ x0 ∈ shell n, ∀ A : WarmAlgorithm (dn n),
        (∀ (Ξ : Coef n) (w : ℝ), A.numQueries (Vhard c Ξ) x0 w < QQ n) →
        ((mu n).prod seedLaw)
            {z | 0 < gate c (z.1 - shift c x0) (lastLvl n)
                  (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) ∧
              blk (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) (lastLvl n) ≠ 0 ∧
              rhoStar n ≤
                dproj (lastLvl n) (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) x0} ≤
          ENNReal.ofReal (((n : ℝ) ^ 10)⁻¹) := by
  obtain ⟨C6, -, ⟨n6, h6a⟩, h6b⟩ := SampQueryLB.WarmSLC.theorem_6
  obtain ⟨n59, h59⟩ := SampQueryLB.WarmSLC.lemma_5_9
  obtain ⟨n56, h56⟩ := SampQueryLB.WarmSLC.corollary_5_6
  refine forChosenConstants_mono (fun c _ hCg hη _ hlam _ hP => ?_)
    (forChosenConstants_and h6b SampQueryLB.WarmSLC.lemma_4_5)
  obtain ⟨hb, n45, h45⟩ := hP
  have hbe := hb zseq zseq_bounds zseq_growth (1 / 20) (by norm_num)
  obtain ⟨nb, hnb⟩ := Filter.eventually_atTop.1 hbe
  obtain ⟨nQ, hnQ⟩ := Filter.eventually_atTop.1 (eventually_le_hh 1)
  refine ⟨max (max (max n6 n59) (max n56 n45)) (max (max nb nQ) 2), fun n hn x0 hx0 A hA => ?_⟩
  have hn6 : n6 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)
  have hn59 : n59 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)
  have hn56 : n56 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn)
  have hn45 : n45 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn)
  have hnb' : nb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hn)
  have hnQ' : nQ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have hQ : 4 ≤ QQ n := two_pow_le_QQ (hnQ n hnQ')
  have l45 := h45 n hn45
  have l59 := h59 n hn59
  have l6 := h6a n hn6
  have lb := hnb n hnb'
  have hz0 : 0 < zetaP n := zetaP_pos hn0
  have hz1 : zetaP n < 1 / 2 := zetaP_lt_half hn0
  have hβ : ∀ i : Lvl n, 0 < beta c n i := fun i => beta_pos c hCg hη hlam n i
  -- Fact 14 at every level
  have hpair : ∀ i : Lvl n, PairBound c x0 i (zetaP n) := by
    intro i
    obtain ⟨h1, -, -, ⟨sim, hsm, hsc, hss⟩, ⟨sim0, hs0m, hs0c, hs0s⟩⟩ := l45 i
    refine pairBound_of c hnpos (hβ i) hx0 hQ h1 ⟨sim, sim0, hsm, hs0m, hsc, hs0c, hss, hs0s⟩ ?_
    intro q hq1 hqQ O _ _ μO _ A'
    obtain ⟨B, -, hB⟩ := l6 i q hq1 O μO A'
    refine ⟨B, le_trans (measure_mono ?_) (hB (zetaP n) hz0 hz1)⟩
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    intro hall
    refine hz fun p => ?_
    have herr := lb i q hq1 hqQ
    rw [zseq_of_ne hn0] at herr
    refine (hall p).trans (le_trans herr ?_)
    have hβi := hβ i
    linarith
  -- the decoupling at every level
  have hdec : ∀ i : Lvl n, DecoupBound c x0 i (rP n) (deltaP n) := fun i =>
    decoupBound_of c x0 i l59.1 (h56 n hn56 i)
  have hqr : (QQ n : ℝ) * rP n ≤ ((QQ n : ℝ) ^ 32)⁻¹ := by
    have h1 := l59.2.1
    have hQ0 : (0 : ℝ) ≤ (QQ n : ℝ) ^ 32 := by positivity
    have e : (PP n : ℝ) ^ (-(1 / 2 : ℝ)) = ((QQ n : ℝ) ^ 32)⁻¹ := by
      have e64 : (PP n : ℝ) = ((QQ n : ℝ) ^ 32) ^ 2 := by
        rw [PP_cast]
        ring
      rw [e64, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hQ0]
    rw [e] at h1
    exact h1.le
  have hlev := levels c hnpos hx0 (rP_pos n).le hqr hpair hdec
    (fun j Ξ x hg => ((l45 j).1 Ξ x hg).1)
    (fun i Ξ x h0 => ((l45 i).2.2.1 Ξ x h0).2) (hh n) (Nat.lt_succ_self _)
  have hfin := final_of_level c hQ hlev A hA
  exact le_trans hfin (ENNReal.ofReal_le_ofReal (eR_final hn2 l59.2.2.1))

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ForChosenConstants fun c => ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ x0 ∈ shell n, ∀ A : WarmAlgorithm (dn n),
        (∀ (Ξ : Coef n) (w : ℝ), A.numQueries (Vhard c Ξ) x0 w < QQ n) →
        ((mu n).prod seedLaw)
            {z | 0 < gate c (z.1 - shift c x0) (lastLvl n) (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) ∧
              blk (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) (lastLvl n) ≠ 0 ∧
              rhoStar n ≤
                dproj (lastLvl n) (A.output (Vhard c (z.1 - shift c x0)) x0 z.2) x0} ≤
          ENNReal.ofReal (((n : ℝ) ^ 10)⁻¹) :=
  SampQueryLB.Dev.lemma_7_3_main

end
