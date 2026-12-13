-- Prove2me | solution 1 for PerishableInventory.two_target_remaining_saving
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T22:13:07.193974+00:00
-- url     : https://prove2.me/submissions/fd55860c-5341-4365-abaf-c23e65bf235b

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_c4.hex_d6.Thm_PerishableInventory_onhand_count_savings
import Theorems.hex_ab.hex_68.Thm_PerishableInventory_one_level_guarantee_root

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Proof of eq. (17) of "A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory
Systems": `0 ≤ C(π_2) - C* ≤ x_⋆ (C_1 - B) - 8G/9`. The upper bound adds the saving of at least
`8G/9` of the two-target rule (Proposition 5, `onhand_count_savings`, with `K = 2`) to the bound
`C_1 - C* ≤ x_⋆ (C_1 - B)` of Theorem 1 (`one_level_guarantee_root`). The lower bound holds because
the two-target rule is an admissible policy: its targets are a measurable function of the on-hand
inventory, which is determined by past demands. -/

/-- The count-based rule is measurable for every spacing `Δ`: it is an affine function of the
number of exceeded cutoffs, and this number is nondecreasing in the on-hand inventory. -/
lemma p17_countRule_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ) (K : ℕ) :
    Measurable (countRule S m h p w s Δ K) := by
  classical
  unfold countRule countLevel
  refine measurable_const.add
    (((measurable_const.mul (Monotone.measurable ?_)).mul measurable_const).div_const _)
  intro x x' hx
  simp only
  exact_mod_cast Finset.card_le_card (fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hi1, y, hy, hlt⟩ := hi
    exact ⟨hi1, y, ⟨hy.1, lt_of_lt_of_le hy.2 hx⟩, hlt⟩)

lemma p17_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma p17_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma p17_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (p17_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (p17_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

/-- The stock of a store run by a measurable on-hand rule is adapted to the filtration. -/
lemma p17_state_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hr : Measurable rule) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => onHandState m rule (fun i => S.D i ω) t) := by
  induction t with
  | zero => simp only [onHandState]; exact measurable_const
  | succ t ih =>
    simp only [onHandState]
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => onHandState m rule (fun i => S.D i ω) t) :=
      ih.mono (S.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[S.𝓕 (t + 1)] (fun ω => rule (∑ k ∈ Finset.range m,
        onHandState m rule (fun i => S.D i ω) t k)) :=
      hr.comp (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp h1))
    exact (p17_age_meas m).comp (h1.prodMk (h2.prodMk (S.meas t)))

/-- The targets of a measurable on-hand rule form an admissible policy. -/
noncomputable def p17Pol {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hr : Measurable rule) : Policy S :=
  ⟨fun t ω => onHandTarget m rule (fun i => S.D i ω) t, fun t =>
    hr.comp (Finset.measurable_sum _ (fun k _ =>
      (measurable_pi_apply k).comp (p17_state_meas S m rule hr t)))⟩

/-- The unrestricted optimum is at most the cost of any measurable on-hand rule. -/
lemma p17_opt_le {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) (rule : ℝ → ℝ)
    (hr : Measurable rule) :
    optCost μ m h p w ≤
      avgCost S m h p w (fun t ω => onHandTarget m rule (fun i => S.D i ω) t) :=
  iInf₂_le (f := fun (S' : DemandEnv μ) (π : Policy S') => avgCost S' m h p w π.y) S
    (p17Pol S m rule hr)

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) :
    optCost μ m h p w ≤ avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) ∧
      avgCost S m h p w (fun t ω => onHandTarget m
          (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) + ENNReal.ofReal (8 / 9 * G)
        ≤ optCost μ m h p w +
          ENNReal.ofReal x * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) := by
  refine ⟨p17_opt_le S m h p w _ (p17_countRule_meas S m h p w sStar Δ 2), ?_⟩
  -- Proposition 5, claim 2, with `K = 2`: `C(π_2) + (8/9) G ≤ C_1`.
  have hP5 := (onhand_count_savings μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest
    β lam H Δ G hβ hlam hH hΔ hG).2.1 2 (by norm_num)
  have hcoef : (1 - 1 / (2 * ((2 : ℕ) : ℝ) - 1) ^ 2) = (8 / 9 : ℝ) := by norm_num
  rw [hcoef] at hP5
  -- Theorem 1: `C_1 - C* ≤ x (C_1 - B)`, that is, `C_1 ≤ C* + x (C_1 - B)`.
  have hT1 := (one_level_guarantee_root μ hμ hint m (by omega) h p w hh hp hw x hx0 hx1 hψ).1
  have hC1 : menuCost μ m h p w 1 ≤ optCost μ m h p w +
      ENNReal.ofReal x * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) := by
    rw [add_comm]
    exact tsub_le_iff_right.mp hT1
  exact hP5.trans hC1
