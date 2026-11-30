-- Prove2me | solution 1 for WildeQIT.PinskerRefined.theorem_10_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:54.370437+00:00
-- url     : https://prove2.me/submissions/e9b71cab-1ea8-46ef-a219-8ad1544f0ae6

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_25.hex_87.Def_WildeQIT_condMutualInfo
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist
import Definitions.hex_4c.hex_8c.Def_WildeQIT_relEntropy
import Definitions.hex_69.hex_1d.Def_WildeQIT_PinskerRefined_markovLaw
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
import Theorems.hex_39.hex_a3.Thm_WildeQIT_PinskerRefined_theorem_10_8_1
import Theorems.hex_8e.hex_ba.Thm_WildeQIT_ZhangAudenaert_zhang_audenaert
import Theorems.hex_2d.hex_ea.Thm_WildeQIT_PinskerRefined_mutualInfo_eq_relEntropy
import Theorems.hex_2a.hex_19.Thm_WildeQIT_PinskerRefined_mutualInfo_swap

open WildeQIT Finset

namespace WildeQIT.PRAux

lemma mul_logb_div' (a b : ℝ) (hb : b ≠ 0) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · rw [Real.logb_div h hb]; ring

lemma mul_logb_div (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · exact mul_logb_div' a b (h.trans_le hab).ne'

lemma mul_logb_div_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : a ≤ c) :
    a * Real.logb 2 (a / (b * c)) =
      a * Real.logb 2 a - a * Real.logb 2 b - a * Real.logb 2 c := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · have hb' : b ≠ 0 := (h.trans_le hb).ne'
    have hc' : c ≠ 0 := (h.trans_le hc).ne'
    rw [Real.logb_div h.ne' (mul_ne_zero hb' hc'), Real.logb_mul hb' hc']; ring

lemma binaryEntropy_eq (t : ℝ) : binaryEntropy t = (Real.log 2)⁻¹ • Real.binEntropy t := by
  unfold binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv, smul_eq_mul]
  ring

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have h := Real.strictConcave_binEntropy.concaveOn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : binaryEntropy = fun t => (Real.log 2)⁻¹ • Real.binEntropy t := by
    funext t; exact binaryEntropy_eq t
  rw [this]
  exact h.smul (inv_nonneg.2 h2.le)

lemma binaryEntropy_jensen {ι : Type} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, w i * binaryEntropy (t i) ≤ binaryEntropy (∑ i ∈ s, w i * t i) := by
  simpa [smul_eq_mul] using concaveOn_binaryEntropy.le_map_sum hw hw1 ht

lemma half_traceDist_mem {α : Type} [Fintype α] (p q : FinDist α) :
    1 / 2 * classicalTraceDist p.prob q.prob ∈ Set.Icc (0:ℝ) 1 := by
  unfold classicalTraceDist
  have h0 : 0 ≤ ∑ x, |p.prob x - q.prob x| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ x, |p.prob x - q.prob x| ≤ ∑ x, (p.prob x + q.prob x) :=
    sum_le_sum fun x _ => by
      rw [abs_le]; constructor <;> linarith [p.nonneg x, q.nonneg x]
  rw [sum_add_distrib, p.sum_eq_one, q.sum_eq_one] at h1
  constructor <;> linarith

lemma condEntropy_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    condEntropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) +
      ∑ y, p.snd.prob y * Real.logb 2 (p.snd.prob y) := by
  unfold condEntropy
  have hle : ∀ x y, p.prob (x, y) ≤ p.snd.prob y := fun x y => by
    simp only [FinDist.snd_prob]
    exact single_le_sum (f := fun x => p.prob (x, y)) (fun i _ => p.nonneg _) (mem_univ x)
  simp_rw [mul_logb_div _ _ (p.nonneg _) (hle _ _), sum_sub_distrib]
  rw [sum_comm (f := fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y))]
  simp_rw [← sum_mul]
  simp only [FinDist.snd_prob]
  ring

lemma entropy_pair {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    entropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) := by
  unfold entropy; rw [Fintype.sum_prod_type]

lemma mutualInfo_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p = entropy p.fst + entropy p.snd - entropy p := by
  unfold mutualInfo
  rw [condEntropy_eq, entropy_pair]
  unfold entropy
  ring

end WildeQIT.PRAux


open WildeQIT Finset WildeQIT.PRAux

theorem mutualInfo_le_fst_aux {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p ≤ (1 / 2 * classicalTraceDist p.prob (p.fst.prod p.snd).prob) *
        Real.logb 2 ((Fintype.card α : ℝ) - 1) +
      binaryEntropy (1 / 2 * classicalTraceDist p.prob (p.fst.prod p.snd).prob) := by
  classical
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := p.sum_eq_one
    simp at this
  set B : β → ℝ := fun y => p.snd.prob y with hBdef
  have hBe : ∀ y, B y = ∑ x, p.prob (x, y) := fun y => rfl
  have hB0 : ∀ y, 0 ≤ B y := fun y => p.snd.nonneg y
  have hB1 : ∑ y, B y = 1 := p.snd.sum_eq_one
  have hp0 : ∀ y, B y = 0 → ∀ x, p.prob (x, y) = 0 := by
    intro y hy x
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => p.nonneg (x, y))).1 (by rw [← hBe, hy]) x
      (mem_univ x)
  have hslice : ∀ y, ∃ q : FinDist α, B y ≠ 0 → ∀ x, q.prob x = p.prob (x, y) / B y := by
    intro y
    by_cases hy : B y = 0
    · exact ⟨p.fst, fun h => absurd hy h⟩
    · refine ⟨⟨fun x => p.prob (x, y) / B y, fun x => div_nonneg (p.nonneg _) (hB0 y), ?_⟩,
        fun _ x => rfl⟩
      rw [← sum_div, ← hBe, div_self hy]
  choose q hq using hslice
  set L := Real.logb 2 ((Fintype.card α : ℝ) - 1)
  set T : β → ℝ := fun y => 1 / 2 * classicalTraceDist p.fst.prob (q y).prob with hTdef
  have hBH : ∀ y, B y * entropy (q y) = -∑ x, p.prob (x, y) * Real.logb 2 (p.prob (x, y) / B y) := by
    intro y
    by_cases hy : B y = 0
    · simp [hy, hp0 y hy]
    · unfold entropy
      rw [mul_neg, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [hq y hy x, ← mul_assoc, mul_div_cancel₀ _ hy]
  have hMI : mutualInfo p = ∑ y, B y * (entropy p.fst - entropy (q y)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hB1, one_mul, hBH]
    unfold mutualInfo condEntropy
    rw [sum_neg_distrib, sum_comm]
  have hBT : ∀ y, B y * T y = 1 / 2 * ∑ x, |p.prob (x, y) - p.fst.prob x * B y| := by
    intro y
    simp only [hTdef, classicalTraceDist]
    by_cases hy : B y = 0
    · simp [hy, hp0 y hy]
    · rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [hq y hy x, ← abs_of_nonneg (hB0 y), ← abs_mul, abs_of_nonneg (hB0 y), abs_sub_comm]
      congr 1
      field_simp
  have hT : ∑ y, B y * T y = 1 / 2 * classicalTraceDist p.prob (p.fst.prod p.snd).prob := by
    simp_rw [hBT, ← mul_sum]
    unfold classicalTraceDist
    rw [Fintype.sum_prod_type, sum_comm]
    rfl
  have hZA : ∀ y, entropy p.fst - entropy (q y) ≤ T y * L + binaryEntropy (T y) := fun y =>
    (le_abs_self _).trans ((ZhangAudenaert.zhang_audenaert (α := α)).1 p.fst (q y))
  have hTmem : ∀ y ∈ (univ : Finset β), T y ∈ Set.Icc (0:ℝ) 1 := fun y _ =>
    half_traceDist_mem p.fst (q y)
  calc mutualInfo p = ∑ y, B y * (entropy p.fst - entropy (q y)) := hMI
    _ ≤ ∑ y, B y * (T y * L + binaryEntropy (T y)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hZA y) (hB0 y)
    _ = (∑ y, B y * T y) * L + ∑ y, B y * binaryEntropy (T y) := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ ≤ (∑ y, B y * T y) * L + binaryEntropy (∑ y, B y * T y) := by
        gcongr
        exact binaryEntropy_jensen _ _ _ (fun y _ => hB0 y) hB1 hTmem
    _ = _ := by rw [hT]

theorem solution {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    let Δ : ℝ := 1 / 2 * classicalTraceDist p.prob (p.fst.prod p.snd).prob
    2 / Real.log 2 * Δ ^ 2 ≤ mutualInfo p ∧
      mutualInfo p ≤
        Δ * Real.logb 2 (((min (Fintype.card α) (Fintype.card β) : ℕ) : ℝ) - 1) +
          binaryEntropy Δ := by
  intro Δ
  constructor
  · have hP := WildeQIT.PinskerRefined.theorem_10_8_1 p (p.fst.prod p.snd).prob
      (fun t => (p.fst.prod p.snd).nonneg t) (p.fst.prod p.snd).sum_eq_one.le
    rw [WildeQIT.PinskerRefined.mutualInfo_eq_relEntropy, EReal.coe_le_coe_iff] at hP
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 2 / Real.log 2 * Δ ^ 2 =
        1 / (2 * Real.log 2) * classicalTraceDist p.prob (p.fst.prod p.snd).prob ^ 2 := by
      simp only [Δ]; field_simp
    rw [this]; exact hP
  · rcases le_total (Fintype.card α) (Fintype.card β) with h | h
    · rw [min_eq_left h]
      exact mutualInfo_le_fst_aux p
    · rw [min_eq_right h]
      have hs := mutualInfo_le_fst_aux p.swap
      rw [WildeQIT.PinskerRefined.mutualInfo_swap] at hs
      have htd : classicalTraceDist p.swap.prob (p.swap.fst.prod p.swap.snd).prob =
          classicalTraceDist p.prob (p.fst.prod p.snd).prob := by
        unfold classicalTraceDist
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        show |p.prob (x, y) - p.snd.prob y * p.fst.prob x| =
          |p.prob (x, y) - p.fst.prob x * p.snd.prob y|
        rw [mul_comm]
      rw [htd] at hs
      exact hs
