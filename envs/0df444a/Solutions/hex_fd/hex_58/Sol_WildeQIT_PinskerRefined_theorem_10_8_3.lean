-- Prove2me | solution 1 for WildeQIT.PinskerRefined.theorem_10_8_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:54.824376+00:00
-- url     : https://prove2.me/submissions/2706935b-2157-47df-ae8a-55260a575901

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
import Theorems.hex_c5.hex_6b.Thm_WildeQIT_PinskerRefined_theorem_10_8_2
import Theorems.hex_44.hex_c9.Thm_WildeQIT_PinskerRefined_condMutualInfo_eq_relEntropy_markovLaw
import Theorems.hex_67.hex_d0.Thm_WildeQIT_PinskerRefined_condMutualInfo_eq_sum_slices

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


open WildeQIT Finset WildeQIT.PRAux WildeQIT.PinskerRefined

theorem solution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) :
    let Δ : ℝ := 1 / 2 * classicalTraceDist p.prob (markovLaw p).prob
    2 / Real.log 2 * Δ ^ 2 ≤ condMutualInfo p ∧
      condMutualInfo p ≤
        Δ * Real.logb 2 (((min (Fintype.card α) (Fintype.card β) : ℕ) : ℝ) - 1) +
          binaryEntropy Δ := by
  intro Δ
  constructor
  · have hP := WildeQIT.PinskerRefined.theorem_10_8_1 p (markovLaw p).prob
      (fun t => (markovLaw p).nonneg t) (markovLaw p).sum_eq_one.le
    rw [WildeQIT.PinskerRefined.condMutualInfo_eq_relEntropy_markovLaw,
      EReal.coe_le_coe_iff] at hP
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 2 / Real.log 2 * Δ ^ 2 =
        1 / (2 * Real.log 2) * classicalTraceDist p.prob (markovLaw p).prob ^ 2 := by
      simp only [Δ]; field_simp
    rw [this]; exact hP
  · obtain ⟨r, hr, hdec⟩ := WildeQIT.PinskerRefined.condMutualInfo_eq_sum_slices p
    set C : γ → ℝ := fun z => p.margYZ.snd.prob z with hCdef
    have hC0 : ∀ z, 0 ≤ C z := fun z => p.margYZ.snd.nonneg z
    have hC1 : ∑ z, C z = 1 := p.margYZ.snd.sum_eq_one
    have hr' : ∀ x y z, C z * (r z).prob (x, y) = p.prob (x, y, z) := hr
    set L := Real.logb 2 (((min (Fintype.card α) (Fintype.card β) : ℕ) : ℝ) - 1)
    set D : γ → ℝ := fun z =>
      1 / 2 * classicalTraceDist (r z).prob ((r z).fst.prod (r z).snd).prob with hDdef
    have hfst : ∀ z x, C z * (r z).fst.prob x = ∑ y, p.prob (x, y, z) := by
      intro z x
      simp only [FinDist.fst_prob, mul_sum]
      exact sum_congr rfl fun y _ => hr' x y z
    have hsnd : ∀ z y, C z * (r z).snd.prob y = ∑ x, p.prob (x, y, z) := by
      intro z y
      simp only [FinDist.snd_prob, mul_sum]
      exact sum_congr rfl fun x _ => hr' x y z
    have hCD : ∀ z, C z * D z = 1 / 2 * ∑ x, ∑ y, |p.prob (x, y, z) - (markovLaw p).prob (x, y, z)| := by
      intro z
      simp only [hDdef, classicalTraceDist, Fintype.sum_prod_type, FinDist.prod_prob]
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hmk : (markovLaw p).prob (x, y, z) =
          (∑ y, p.prob (x, y, z)) * (∑ x, p.prob (x, y, z)) / C z := rfl
      rw [hmk, ← abs_of_nonneg (hC0 z), ← abs_mul, abs_of_nonneg (hC0 z)]
      congr 1
      by_cases hz : C z = 0
      · have h0 : p.prob (x, y, z) = 0 := by rw [← hr' x y z, hz, zero_mul]
        rw [hz, h0]; simp
      · rw [← hfst z x, ← hsnd z y, ← hr' x y z]
        field_simp
    have hsumD : ∑ z, C z * D z = Δ := by
      simp_rw [hCD, ← mul_sum]
      simp only [Δ, classicalTraceDist, Fintype.sum_prod_type]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    have hMI : ∀ z, mutualInfo (r z) ≤ D z * L + binaryEntropy (D z) := fun z =>
      (WildeQIT.PinskerRefined.theorem_10_8_2 (r z)).2
    have hDmem : ∀ z ∈ (univ : Finset γ), D z ∈ Set.Icc (0:ℝ) 1 := fun z _ =>
      half_traceDist_mem (r z) ((r z).fst.prod (r z).snd)
    calc condMutualInfo p = ∑ z, C z * mutualInfo (r z) := hdec
      _ ≤ ∑ z, C z * (D z * L + binaryEntropy (D z)) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hMI z) (hC0 z)
      _ = (∑ z, C z * D z) * L + ∑ z, C z * binaryEntropy (D z) := by
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun z _ => ?_
          ring
      _ ≤ (∑ z, C z * D z) * L + binaryEntropy (∑ z, C z * D z) := by
          gcongr
          exact binaryEntropy_jensen _ _ _ (fun z _ => hC0 z) hC1 hDmem
      _ = _ := by rw [hsumD]
