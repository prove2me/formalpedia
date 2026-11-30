-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.reduction_attempt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:13:33.804818+00:00
-- url     : https://prove2.me/submissions/d99e93f8-a820-4061-9ed3-c8b2c6a840ee

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
import Definitions.hex_93.hex_1d.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Core
import Theorems.hex_75.hex_54.Thm_SubsetSumPartialMatch_SubsetSum_att_capped_enumeration
import Theorems.hex_13.hex_8d.Thm_SubsetSumPartialMatch_SubsetSum_att_pipeline
import Theorems.hex_31.hex_93.Thm_SubsetSumPartialMatch_SubsetSum_att_scan_overflow_prob
import Theorems.hex_e2.hex_7f.Thm_SubsetSumPartialMatch_SubsetSum_att_cost_bound
import Theorems.hex_a9.hex_bd.Thm_SubsetSumPartialMatch_SubsetSum_recover_solution
import Theorems.hex_a4.hex_f5.Thm_SubsetSumPartialMatch_SubsetSum_good_layer_exists
import Theorems.hex_78.hex_59.Thm_SubsetSumPartialMatch_SubsetSum_filter_survival

namespace SubsetSumPartialMatch.SubsetSum.ATTGlue
open SubsetSumPartialMatch.SubsetSum

theorem hp_mono {p : ℕ} {E F : ℕ → ℕ → Prop}
    (h : ∀ a b, a < p → b < p → E a b → F a b) : hashProb p E ≤ hashProb p F := by
  classical
  unfold hashProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, h _ _ hx.1.1 hx.1.2 hx.2⟩)

theorem hp_or (p : ℕ) (E F : ℕ → ℕ → Prop) :
    hashProb p (fun a b => E a b ∨ F a b) ≤ hashProb p E + hashProb p F := by
  classical
  unfold hashProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  beta_reduce
  have : ((Finset.range p ×ˢ Finset.range p).filter fun ab => E ab.1 ab.2 ∨ F ab.1 ab.2) ⊆
      ((Finset.range p ×ˢ Finset.range p).filter fun ab => E ab.1 ab.2) ∪
      ((Finset.range p ×ˢ Finset.range p).filter fun ab => F ab.1 ab.2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have h3 : ((((Finset.range p ×ˢ Finset.range p).filter fun ab => E ab.1 ab.2 ∨ F ab.1 ab.2).card
      : ℕ) : ℝ) ≤ (((Finset.range p ×ˢ Finset.range p).filter fun ab => E ab.1 ab.2).card : ℕ) +
      (((Finset.range p ×ˢ Finset.range p).filter fun ab => F ab.1 ab.2).card : ℕ) := by
    exact_mod_cast h2
  convert h3 using 4
  rfl

theorem hp_not {p : ℕ} (hp : 0 < p) (E : ℕ → ℕ → Prop) :
    hashProb p (fun a b => ¬ E a b) = 1 - hashProb p E := by
  classical
  unfold hashProb
  have hpR : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  beta_reduce
  have key := Finset.card_filter_add_card_filter_not
    (s := Finset.range p ×ˢ Finset.range p) (fun ab : ℕ × ℕ => E ab.1 ab.2)
  rw [Finset.card_product, Finset.card_range] at key
  have k2 : ((((Finset.range p ×ˢ Finset.range p).filter fun ab => E ab.1 ab.2).card : ℕ) : ℝ) +
      (((Finset.range p ×ˢ Finset.range p).filter fun ab => ¬ E ab.1 ab.2).card : ℕ) =
      (p : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast key
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpR.ne', add_comm]
  convert k2 using 4
  ext x; simp

theorem const_env (K : ℕ) : IsSubexpEnvelope (fun _ => max 1 K) := by
  refine ⟨fun _ => le_max_left _ _, ?_⟩
  exact tendsto_const_div_atTop_nhds_zero_nat _

theorem pad_mod (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) : 2 ^ hashBits z τ = hashModulus (padZ z) τ := rfl

theorem padLen_ge (n : ℕ) : n ≤ padLen n := by unfold padLen; omega
theorem padLen_le (n : ℕ) : padLen n ≤ n + 5 := by unfold padLen; omega
theorem padLen_dvd (n : ℕ) : 6 ∣ padLen n := ⟨_, rfl⟩
theorem padLen_pos {n : ℕ} (h : 0 < n) : 0 < padLen n := by unfold padLen; omega

/-- truncating the padded witness -/
def trunc {n : ℕ} (c : Fin (padLen n) → Bool) : Fin n → Bool :=
  fun i => c ⟨i.val, lt_of_lt_of_le i.isLt (padLen_ge n)⟩

def padC {n : ℕ} (c : Fin n → Bool) : Fin (padLen n) → Bool :=
  fun i => if h : i.val < n then c ⟨i.val, h⟩ else false

theorem sum_pad {n : ℕ} (F : Fin (padLen n) → ℤ) (hF : ∀ i : Fin (padLen n), n ≤ i.val → F i = 0) :
    ∑ i, F i = ∑ i : Fin n, F ⟨i.val, lt_of_lt_of_le i.isLt (padLen_ge n)⟩ := by
  classical
  have hle := padLen_ge n
  have e : ∑ i : Fin n, F ⟨i.val, lt_of_lt_of_le i.isLt (padLen_ge n)⟩ =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle), F i := by
    rw [Finset.sum_map]; rfl
  rw [e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hF
  by_contra hlt
  apply hx
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨⟨x.val, by omega⟩, rfl⟩

theorem isSolution_trunc {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (c : Fin (padLen n) → Bool)
    (h : IsSolution (padZ z) τ c) : IsSolution z τ (trunc c) := by
  unfold IsSolution at h ⊢
  rw [sum_pad] at h
  · convert h using 2 with i
    simp [trunc, padZ]
    rfl
  · intro i hi; simp [padZ, show ¬ i.val < n by omega]

theorem isSolution_pad {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (c : Fin n → Bool)
    (h : IsSolution z τ c) : IsSolution (padZ z) τ (padC c) := by
  unfold IsSolution at h ⊢
  rw [sum_pad]
  · convert h using 2 with i
    simp [padC, padZ]
  · intro i hi; simp [padZ, show ¬ i.val < n by omega]

theorem take_sol {n : ℕ} (c : Fin (padLen n) → Bool) :
    (if (solutionWords c).head? = some 1 then 1 :: ((solutionWords c).drop 1).take n
      else noSolutionWords) = solutionWords (trunc c) := by
  simp only [solutionWords, List.head?_cons, if_true, List.drop_one, List.tail_cons]
  congr 1
  apply List.ext_getElem
  · simp [padLen_ge n]
  · intro i h1 h2
    simp [trunc]
    rfl

theorem take_nosol (n : ℕ) :
    (if (noSolutionWords).head? = some 1 then 1 :: ((noSolutionWords).drop 1).take n
      else noSolutionWords) = noSolutionWords := by
  simp [noSolutionWords]

theorem sol_ne_nosol {n : ℕ} (c : Fin n → Bool) : solutionWords c ≠ noSolutionWords := by
  simp [solutionWords, noSolutionWords]


theorem dot_add {n : ℕ} (a b z : Fin n → ℤ) : dot (a + b) z = dot a z + dot b z := by
  unfold dot; simp [add_mul, Finset.sum_add_distrib]

theorem dot_sub {n : ℕ} (a b z : Fin n → ℤ) : dot (a - b) z = dot a z - dot b z := by
  unfold dot; simp [sub_mul, Finset.sum_sub_distrib]

theorem dot_boolVec {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (c : Fin n → Bool) :
    IsSolution z τ c ↔ dot (boolVec c) z = τ := by
  unfold IsSolution dot boolVec
  constructor <;> intro h <;> rw [← h] <;> congr 1 <;> ext i <;> split_ifs <;> simp

theorem pf_sol {n : ℕ} {z : Fin n → ℤ} {τ : ℤ} {a b : Fin n → ℤ} {c : Fin n → Bool}
    (h : PairFormsSolution z τ a b c) : IsSolution z τ c := by
  rw [dot_boolVec, ← h.2, dot_add]
  have := h.1; unfold leftKey rightKey at this; linarith

theorem correct_pair {n : ℕ} {z : Fin n → ℤ} {τ : ℤ} {c : Fin n → Bool} (hc : IsSolution z τ c)
    {ℓ w : ℕ} {k : ℤ} (hk : k ∈ correctKeys z c ℓ w) :
    ∃ a ∈ leftList n ℓ, boolVec c - a ∈ rightList n ℓ w ∧ leftKey z a = k ∧
      rightKey z τ (boolVec c - a) = k ∧ PairFormsSolution z τ a (boolVec c - a) c := by
  unfold correctKeys at hk
  rw [Finset.mem_image] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  rw [Finset.mem_filter] at ha
  have hr : rightKey z τ (boolVec c - a) = leftKey z a := by
    unfold rightKey leftKey; rw [dot_sub, (dot_boolVec z τ c).1 hc]; ring
  exact ⟨a, ha.1, ha.2, rfl, hr, hr.symm, by simp⟩

theorem prob_numeric {n m : ℕ} (hn : 6 ≤ n) (hm1 : n ≤ m) (hm2 : m ≤ n + 5) :
    1 / (2 * (n : ℝ)) + 1 / (4 * (m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) / 3 + 3) := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ m := by exact_mod_cast hm1
  have h2 : (m : ℝ) ≤ n + 5 := by exact_mod_cast hm2
  have hnp : (0 : ℝ) < n := by linarith
  have e1 : 1 / (4 * (m : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have e2 : 1 / (((n : ℝ) + 5) / 3 + 3) ≤ 1 / ((m : ℝ) / 3 + 3) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have e3 : 1 / (2 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / (((n : ℝ) + 5) / 3 + 3) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith


/-- `f` grows slower than every exponential. -/
def SubE (f : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (2 : ℝ) ^ (δ * n)

theorem SubE.mono {f g : ℕ → ℝ} (hg : SubE g) (h : ∀ n, f n ≤ g n) : SubE f := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hg δ hδ
  exact ⟨N, fun n hn => (h n).trans (hN n hn)⟩

theorem SubE.mul {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) : SubE (fun n => f n * g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e]
  exact mul_le_mul (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn)) (hg0 n)
    (by positivity)

theorem SubE.add {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) : SubE (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ : ∃ N3 : ℕ, 2 / δ ≤ N3 := exists_nat_ge _
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn3 : (2 / δ : ℝ) ≤ n := h3.trans (by exact_mod_cast le_of_max_le_right hn)
  have hδn : 1 ≤ δ / 2 * n := by
    rw [div_le_iff₀ hδ] at hn3; nlinarith
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2le : (2 : ℝ) ≤ 2 ^ (δ / 2 * n) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ (δ / 2 * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδn
  have := h1 n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have := h2 n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  rw [e]; nlinarith

theorem SubE.const (K : ℝ) : SubE (fun _ => K) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨N, fun n hn => ?_⟩
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← this]; exact hN n hn

theorem SubE.linear : SubE (fun n => (n : ℝ)) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hpos : (0 : ℝ) < (2 ^ δ) ^ n := by positivity
  rw [pow_one, div_lt_one hpos] at h
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  linarith

theorem SubE.littleO {g : ℕ → ℝ} (hg : Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ))) :
    SubE (fun n => (2 : ℝ) ^ g n) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg.bound hδ)
  refine ⟨N, fun n hn => Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_⟩
  have := hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at this
  exact (le_abs_self _).trans this

theorem SubE.littleO_pad {g : ℕ → ℝ}
    (hg : Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ))) :
    SubE (fun n => (2 : ℝ) ^ g (padLen n)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg.bound (show 0 < δ / 2 by positivity))
  refine ⟨N + 5, fun n hn => Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_⟩
  have hp1 : N ≤ padLen n := by unfold padLen; omega
  have hp2 : padLen n ≤ n + 5 := by unfold padLen; omega
  have := hN _ hp1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at this
  have h2 : ((padLen n : ℕ) : ℝ) ≤ n + 5 := by exact_mod_cast hp2
  have h3 : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  nlinarith [le_abs_self (g (padLen n))]

theorem SubE.env {B : ℕ → ℕ} (hB : IsSubexpEnvelope B) : SubE (fun n => (B n : ℝ)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hB.2.eventually (Iio_mem_nhds hδ))
  refine ⟨N + 1, fun n hn => ?_⟩
  have h := hN n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB1 : (1 : ℝ) ≤ B n := by exact_mod_cast hB.1 n
  have h' : Real.logb 2 (B n) / n < δ := h
  rw [div_lt_iff₀ hnpos] at h'
  have : (B n : ℝ) = 2 ^ (Real.logb 2 (B n)) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  show (B n : ℝ) ≤ _
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h'.le

theorem SubE.shift {f : ℕ → ℝ} (hf : SubE f) (j : ℕ) : SubE (fun n => f (n - j)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hf δ hδ
  refine ⟨N + j, fun n hn => (hN (n - j) (by omega)).trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  nlinarith

theorem SubE.envelope {f : ℕ → ℕ} (h1 : ∀ n, 1 ≤ f n) (hf : SubE (fun n => (f n : ℝ))) :
    IsSubexpEnvelope f := by
  refine ⟨h1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := hf (δ / 2) (by positivity)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf1 : (1 : ℝ) ≤ f n := by exact_mod_cast h1 n
  have hl0 : 0 ≤ Real.logb 2 (f n) := Real.logb_nonneg (by norm_num) hf1
  have hl1 : Real.logb 2 (f n) ≤ δ / 2 * n := by
    have := hN n (by omega)
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hnpos]
  nlinarith



theorem ofFn_padZ {n : ℕ} (z : Fin n → ℤ) :
    List.ofFn (padZ z) = List.ofFn z ++ List.replicate (padLen n - n) 0 := by
  have hle := padLen_ge n
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getElem_append]
    split_ifs with h
    · simp at h; simp [padZ, h]
    · simp at h; simp [padZ, h]

theorem wordsLen_append (a b : List ℤ) : wordsLen (a ++ b) = wordsLen a + wordsLen b := by
  simp [wordsLen]

theorem wordsLen_replicate0 (k : ℕ) : wordsLen (List.replicate k 0) = k := by
  simp [wordsLen, wordLen]

theorem size_le_self' (k : ℕ) : Nat.size k ≤ k := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem instanceBits_pad {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    instanceBits (padZ z) τ ≤ instanceBits z τ + padLen n + 6 := by
  have hle := padLen_ge n
  have h5 : padLen n ≤ n + 5 := by unfold padLen; omega
  unfold instanceBits instanceWords
  rw [ofFn_padZ]
  simp only [wordsLen, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at *
  have := wordsLen_replicate0 (padLen n - n)
  unfold wordsLen at this
  rw [this]
  have hw : wordLen ((padLen n : ℕ) : ℤ) ≤ padLen n + 1 := by
    unfold wordLen; simp [size_le_self']
  have hw0 : 0 ≤ wordLen ((n : ℕ) : ℤ) := Nat.zero_le _
  omega

theorem natAbs_sum_le (L : List ℤ) : (L.map Int.natAbs).sum + 1 ≤ 2 ^ wordsLen L := by
  induction L with
  | nil => simp [wordsLen]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, wordsLen] at ih ⊢
    have hx : x.natAbs + 1 ≤ 2 ^ wordLen x := by
      unfold wordLen
      have := Nat.lt_size_self x.natAbs
      rw [pow_succ]; omega
    rw [pow_add]
    have h := Nat.mul_le_mul hx ih
    have h2 : x.natAbs + (L.map Int.natAbs).sum + 1 ≤
        (x.natAbs + 1) * ((L.map Int.natAbs).sum + 1) := by
      nlinarith [Nat.zero_le (x.natAbs * (L.map Int.natAbs).sum)]
    exact h2.trans h

theorem nsum_le {n : ℕ} (z : Fin n → ℤ) : Nsum z ≤ 2 ^ n := by
  unfold Nsum prefixSums
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_powerset]
  apply Nat.pow_le_pow_right (by norm_num)
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem hashBits_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    hashBits z τ ≤ padLen n + instanceBits z τ + 2 := by
  unfold hashBits
  set Y := τ.natAbs + ∑ i, (padZ z i).natAbs + 1
  have hY : Y ≤ 2 ^ instanceBits z τ := by
    have h1 : ∑ i, (padZ z i).natAbs = ((List.ofFn z).map Int.natAbs).sum := by
      rw [← List.sum_ofFn (f := fun i => (padZ z i).natAbs)]
      rw [show (List.ofFn fun i => (padZ z i).natAbs) = (List.ofFn (padZ z)).map Int.natAbs by
        simp [List.map_ofFn]; rfl]
      rw [ofFn_padZ]
      simp
    have h2 := natAbs_sum_le (τ :: List.ofFn z)
    have h3 : wordsLen (τ :: List.ofFn z) ≤ instanceBits z τ := by
      unfold instanceBits instanceWords; simp [wordsLen]
    simp only [List.map_cons, List.sum_cons] at h2
    calc Y = τ.natAbs + ((List.ofFn z).map Int.natAbs).sum + 1 := by simp only [Y, h1]
      _ ≤ 2 ^ wordsLen (τ :: List.ofFn z) := by omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h3
  have hN := nsum_le (padZ z)
  have hX : 2 * Nsum (padZ z) * Y < 2 ^ (padLen n + instanceBits z τ + 1 + 1) := by
    calc 2 * Nsum (padZ z) * Y ≤ 2 * 2 ^ padLen n * 2 ^ instanceBits z τ := by gcongr
      _ < 2 * (2 * 2 ^ padLen n * 2 ^ instanceBits z τ) := by
          have : 0 < 2 * 2 ^ padLen n * 2 ^ instanceBits z τ := by positivity
          omega
      _ = _ := by ring
  by_cases h0 : 2 * Nsum (padZ z) * Y = 0
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow h0 hX
    omega

theorem wordLen_lt_pow {α k : ℕ} (h : α < 2 ^ k) : wordLen (α : ℤ) ≤ k + 1 := by
  unfold wordLen; simp [Nat.size_le.2 h]

theorem wordsLen_att {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (hw : w ≤ padLen n / 6)
    (hα : α < 2 ^ hashBits z τ) (hβ : β < 2 ^ hashBits z τ) :
    wordsLen (attWords z τ w α β) ≤ 3 * instanceBits z τ + 3 * padLen n + 7 := by
  unfold attWords
  rw [wordsLen_append]
  have h1 := wordLen_lt_pow hα
  have h2 := wordLen_lt_pow hβ
  have h3 : wordLen (w : ℤ) ≤ w + 1 := by unfold wordLen; simp [size_le_self']
  have h4 := hashBits_le z τ
  have e : wordsLen [(w : ℤ), (α : ℤ), (β : ℤ)] = wordLen w + wordLen α + wordLen β := by
    simp [wordsLen]; ring
  rw [e]
  change wordsLen (instanceWords z τ) + _ ≤ _
  have : instanceBits z τ = wordsLen (instanceWords z τ) := rfl
  have h6 : w ≤ padLen n := le_trans hw (Nat.div_le_self _ _)
  omega

theorem matchWords_length {m : ℕ} (z : Fin m → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin m → ℤ)) :
    (matchWords z τ w ℓ LA LB).length = m + 6 + m * (LA.length + LB.length) := by
  simp [matchWords, instanceWords, recordWords, List.length_flatMap]
  ring

theorem pmCost_mono {n : ℕ} {l r ε s NL NR NL' NR' : ℝ} (h1 : NL ≤ NL') (h2 : NR ≤ NR') :
    pmCost n l r ε s NL NR ≤ pmCost n l r ε s NL' NR' := by
  unfold pmCost; gcongr


theorem xbound {TE TQ W L S Dn g1 g2 Wn n : ℝ} (hS : 0 ≤ S) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (hn : 0 ≤ n) (hWn : 0 ≤ Wn) (hD : Dn = g1 + g2 + Wn + (2 * n + 13)) (hTE : TE ≤ g1 * S)
    (hTQ : TQ ≤ g2 * (1 + S)) (hW : W ≤ Wn) (hL : L ≤ n + 11 + (n + 5) * S) :
    TE + TQ + W + L + 1 ≤ Dn * (1 + S) := by
  subst hD
  nlinarith [mul_nonneg hg1 hS, mul_nonneg hg2 hS, mul_nonneg hWn hS, mul_nonneg hn hS]

theorem hU_lemma {Dn Cc n a : ℝ} (hD : 0 ≤ Dn) (hCc : 0 < Cc) (hn : 0 ≤ n) (ha : 0 ≤ a) :
    Dn * (1 + Cc * (n + 1) ^ 2 * (2 : ℝ) ^ (a * n)) ≤
      Dn * ((1 + Cc) * (n + 1) ^ 2) * (2 : ℝ) ^ (a * n) := by
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a * n) := Real.one_le_rpow (by norm_num) (by positivity)
  have hsq1 : (1 : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ (n + 1) ^ 2 * (2 : ℝ) ^ (a * n) := by nlinarith
  have : 1 + Cc * (n + 1) ^ 2 * (2 : ℝ) ^ (a * n) ≤ (1 + Cc) * (n + 1) ^ 2 * (2 : ℝ) ^ (a * n) := by
    nlinarith
  calc Dn * (1 + Cc * (n + 1) ^ 2 * (2 : ℝ) ^ (a * n))
      ≤ Dn * ((1 + Cc) * (n + 1) ^ 2 * (2 : ℝ) ^ (a * n)) := by gcongr
    _ = _ := by ring

theorem final_est {c a n X V E : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (ha : 0 ≤ a) (hV : 1 ≤ V)
    (hX0 : 0 ≤ X) (hXV : X ≤ V * (2 : ℝ) ^ (a * n))
    (hF : c * (n + 1) * V * (2 + 2 * V + a * (n + 1)) ≤ E) :
    c * (n + 1) * X * (Real.logb 2 (X + 1) + 1) ≤ (2 : ℝ) ^ (a * n) * E := by
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a * n) := Real.one_le_rpow (by norm_num) (by positivity)
  have hpp : (0 : ℝ) < (2 : ℝ) ^ (a * n) := by positivity
  have hVp : 1 ≤ V * (2 : ℝ) ^ (a * n) := by nlinarith
  have hlog : Real.logb 2 (X + 1) ≤ 1 + 2 * V + a * n := by
    have e1 : Real.logb 2 (X + 1) ≤ Real.logb 2 (2 * V * (2 : ℝ) ^ (a * n)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have e2 : Real.logb 2 (2 * V * (2 : ℝ) ^ (a * n)) = 1 + Real.logb 2 V + a * n := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num)
        (by linarith), Real.logb_self_eq_one (by norm_num), Real.logb_rpow (by norm_num)
        (by norm_num)]
    have e3 : Real.logb 2 V ≤ 2 * V := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_le_sub_one_of_pos (show 0 < V by linarith)
      have := Real.log_two_gt_d9
      have : 0 ≤ Real.log V := Real.log_nonneg hV
      nlinarith
    linarith
  have hlog0 : 0 ≤ Real.logb 2 (X + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h1 : Real.logb 2 (X + 1) + 1 ≤ 2 + 2 * V + a * (n + 1) := by nlinarith
  have hcn : 0 ≤ c * (n + 1) := by positivity
  calc c * (n + 1) * X * (Real.logb 2 (X + 1) + 1)
      ≤ c * (n + 1) * (V * (2 : ℝ) ^ (a * n)) * (2 + 2 * V + a * (n + 1)) := by gcongr
    _ = (2 : ℝ) ^ (a * n) * (c * (n + 1) * V * (2 + 2 * V + a * (n + 1))) := by ring
    _ ≤ (2 : ℝ) ^ (a * n) * E := by gcongr


theorem costWithin_nonneg {P : Program} {ω : ℕ → Bool} {inp : List ℤ} {T : ℝ}
    (h : CostWithin P ω inp T) : 0 ≤ T := by
  obtain ⟨t, _, h⟩ := h; exact (Nat.cast_nonneg _).trans h

noncomputable def Sf (Cc a : ℝ) (n : ℕ) : ℝ := Cc * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (a * n)

noncomputable def Df (g1 g2 : ℕ → ℝ) (B : ℕ → ℕ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ g1 n + (2 : ℝ) ^ g2 (padLen n) + (3 * (B n : ℝ) + 3 * ((n : ℝ) + 5) + 7) +
    (2 * (n : ℝ) + 13)

noncomputable def Vf (g1 g2 : ℕ → ℝ) (B : ℕ → ℕ) (Cc : ℝ) (n : ℕ) : ℝ :=
  Df g1 g2 B n * ((1 + Cc) * ((n : ℝ) + 1) ^ 2)

noncomputable def Ff (c a : ℝ) (g1 g2 : ℕ → ℝ) (B : ℕ → ℕ) (Cc : ℝ) (n : ℕ) : ℝ :=
  c * ((n : ℝ) + 1) * Vf g1 g2 B Cc n * (2 + 2 * Vf g1 g2 B Cc n + a * ((n : ℝ) + 1))

theorem Sf_nonneg {Cc a : ℝ} (hCc : 0 < Cc) (n : ℕ) : 0 ≤ Sf Cc a n := by
  unfold Sf; positivity

theorem Df_ge (g1 g2 : ℕ → ℝ) (B : ℕ → ℕ) (n : ℕ) : 2 * (n : ℝ) + 13 ≤ Df g1 g2 B n := by
  unfold Df
  have : (0 : ℝ) ≤ B n := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ (2 : ℝ) ^ g1 n := Real.rpow_nonneg (by norm_num) _
  have : (0 : ℝ) ≤ (2 : ℝ) ^ g2 (padLen n) := Real.rpow_nonneg (by norm_num) _
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith

theorem Df_nonneg (g1 g2 : ℕ → ℝ) (B : ℕ → ℕ) (n : ℕ) : 0 ≤ Df g1 g2 B n := by
  have := Df_ge g1 g2 B n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith

theorem Vf_ge {g1 g2 : ℕ → ℝ} {B : ℕ → ℕ} {Cc : ℝ} (hCc : 0 < Cc) (n : ℕ) :
    1 ≤ Vf g1 g2 B Cc n := by
  unfold Vf
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ (1 + Cc) * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ Df g1 g2 B n := by linarith [Df_ge g1 g2 B n]
  nlinarith

theorem SubE_Ff {c a Cc : ℝ} {g1 g2 : ℕ → ℝ} {B : ℕ → ℕ} (hc : 0 < c) (ha : 0 < a)
    (hCc : 0 < Cc) (hg1o : Asymptotics.IsLittleO Filter.atTop g1 (fun n : ℕ => (n : ℝ)))
    (hg2o : Asymptotics.IsLittleO Filter.atTop g2 (fun n : ℕ => (n : ℝ)))
    (hB : IsSubexpEnvelope B) : SubE (Ff c a g1 g2 B Cc) := by
  have hBs := SubE.env hB
  have hlin1 : SubE (fun n => (n : ℝ) + 1) := SubE.linear.add (SubE.const 1)
  have hlin0 : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + 1 := fun n => by positivity
  have hsq : SubE (fun n => ((n : ℝ) + 1) ^ 2) :=
    (SubE.mul hlin1 hlin1 hlin0 hlin0).mono (fun n => le_of_eq (by ring))
  have hDS : SubE (Df g1 g2 B) := by
    have h3 : SubE (fun n => 3 * (B n : ℝ) + 3 * ((n : ℝ) + 5) + 7) :=
      ((SubE.mul (SubE.const 3) hBs (fun _ => by norm_num) (fun _ => by positivity)).add
        (SubE.mul (SubE.const 3) (SubE.linear.add (SubE.const 5)) (fun _ => by norm_num)
          (fun _ => by positivity))).add (SubE.const 7)
    have h4 : SubE (fun n => 2 * (n : ℝ) + 13) :=
      (SubE.mul (SubE.const 2) SubE.linear (fun _ => by norm_num) (fun _ => by positivity)).add
        (SubE.const 13)
    exact (((SubE.littleO hg1o).add (SubE.littleO_pad hg2o)).add h3).add h4
  have hVS : SubE (Vf g1 g2 B Cc) := SubE.mul hDS
    (SubE.mul (SubE.const (1 + Cc)) hsq (fun _ => by positivity) (fun _ => by positivity))
    (Df_nonneg g1 g2 B) (fun _ => by positivity)
  have hV0 : ∀ n, 0 ≤ Vf g1 g2 B Cc n := fun n => by linarith [Vf_ge (g1 := g1) (g2 := g2) (B := B) hCc n]
  have hW : SubE (fun n => 2 + 2 * Vf g1 g2 B Cc n + a * ((n : ℝ) + 1)) :=
    ((SubE.const 2).add (SubE.mul (SubE.const 2) hVS (fun _ => by norm_num) hV0)).add
      (SubE.mul (SubE.const a) hlin1 (fun _ => ha.le) hlin0)
  exact SubE.mul (SubE.mul (SubE.mul (SubE.const c) hlin1 (fun _ => hc.le) hlin0) hVS
    (fun n => mul_nonneg hc.le (hlin0 n)) hV0) hW
    (fun n => mul_nonneg (mul_nonneg hc.le (hlin0 n)) (hV0 n))
    (fun n => by have := hV0 n; have : (0 : ℝ) ≤ a * ((n : ℝ) + 1) := mul_nonneg ha.le (hlin0 n)
                 linarith)

theorem fin_lemma {c a Cc δ X Y : ℝ} {g1 g2 : ℕ → ℝ} {B : ℕ → ℕ} {n : ℕ} (hc : 0 < c)
    (ha : 0 < a) (hCc : 0 < Cc) (hX0 : 0 ≤ X) (hXU : X ≤ Df g1 g2 B n * (1 + Sf Cc a n))
    (hY : Y = X + 1) (hF : Ff c a g1 g2 B Cc n ≤ (2 : ℝ) ^ (δ * n)) :
    c * ((n : ℝ) + 1) * X * (Real.logb 2 Y + 1) ≤ (2 : ℝ) ^ ((a + δ) * n) := by
  rw [hY]
  have hU := hU_lemma (n := (n : ℝ)) (Df_nonneg g1 g2 B n) hCc (Nat.cast_nonneg n) ha.le
  have h := final_est (c := c) (a := a) (n := (n : ℝ)) (X := X) (V := Vf g1 g2 B Cc n)
    hc.le (Nat.cast_nonneg n) ha.le (Vf_ge hCc n) hX0 (by unfold Vf; unfold Sf at hXU; linarith) hF
  refine h.trans (le_of_eq ?_)
  rw [← Real.rpow_add (by norm_num)]; ring_nf

theorem env_shift {B : ℕ → ℕ} (hB : IsSubexpEnvelope B) :
    IsSubexpEnvelope (fun m => (∑ j ∈ Finset.range 6, B (m - j)) + m + 6) := by
  have hBs := SubE.env hB
  apply SubE.envelope (fun m => by omega)
  have hs := ((((((hBs.shift 0).add (hBs.shift 1)).add (hBs.shift 2)).add
    (hBs.shift 3)).add (hBs.shift 4)).add (hBs.shift 5)).add
    (SubE.linear.add (SubE.const 6))
  refine hs.mono fun m => le_of_eq ?_
  simp [Finset.sum_range_succ]; ring

theorem pad_env {B : ℕ → ℕ} {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (h : instanceBits z τ ≤ B n) :
    instanceBits (padZ z) τ ≤ (∑ j ∈ Finset.range 6, B (padLen n - j)) + padLen n + 6 := by
  have h1 := instanceBits_pad z τ
  have hm1 := padLen_ge n
  have hm2 := padLen_le n
  have h2 : B n ≤ ∑ j ∈ Finset.range 6, B (padLen n - j) := by
    have : B (padLen n - (padLen n - n)) = B n := by congr 1; omega
    rw [← this]
    exact Finset.single_le_sum (f := fun j => B (padLen n - j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

theorem abort_ne {m : ℕ} (z : Fin m → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin m → ℤ)) :
    matchWords z τ w ℓ LA LB ≠ abortWords := by
  intro h
  have := congrArg List.head? h
  simp [matchWords, instanceWords, abortWords] at this

end SubsetSumPartialMatch.SubsetSum.ATTGlue

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.ATTGlue in
theorem solution (l r ξ ε : ℚ) (hadm : AdmissiblePair (l : ℝ) (r : ℝ)) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    ∃ P : Program, Deterministic P ∧ ∃ N₀ : ℕ,
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ), w ≤ padLen n / 6 →
        α < 2 ^ hashBits z τ → β < 2 ^ hashBits z τ →
        Outputs P blankTape (attWords z τ w α β) noSolutionWords ∨
          ∃ c, IsSolution z τ c ∧ Outputs P blankTape (attWords z τ w α β) (solutionWords c)) ∧
      (∀ B : ℕ → ℕ, IsSubexpEnvelope B → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n ≥ N, ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n → ManySums (ξ : ℝ) z →
          ∀ w ≤ padLen n / 6, ∀ α < 2 ^ hashBits z τ, ∀ β < 2 ^ hashBits z τ,
            CostWithin P blankTape (attWords z τ w α β)
              (C * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n))) ∧
      (∀ n ≥ N₀, ∀ (z : Fin n → ℤ) (τ : ℤ), (∃ c, IsSolution z τ c) →
        ∃ w ≤ padLen n / 6,
          hashProb (2 ^ hashBits z τ)
              (fun α β => Outputs P blankTape (attWords z τ w α β) noSolutionWords) ≤
            1 - 1 / (2 * (n : ℝ))) := by
  have hl : (0 : ℚ) ≤ l := by exact_mod_cast hadm.1
  have hr : (0 : ℚ) ≤ r := by exact_mod_cast hadm.2.1
  have hlr2 : l + r ≤ 1 / 2 := by linarith
  have hξR : (0 : ℝ) < ξ := by exact_mod_cast hξ
  have hlrR : (l : ℝ) + r ≤ 1 / 2 - 2 * ξ := by
    have : ((l + r : ℚ) : ℝ) ≤ ((1 / 2 - 2 * ξ : ℚ) : ℝ) := by exact_mod_cast hlr
    push_cast at this; exact this
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεR : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  obtain ⟨E, hEdet, hEspec, hEcost⟩ := att_capped_enumeration l r hl hr hlr2
  obtain ⟨Q, hQdet, hQ⟩ := recover_solution hadm hξR hlrR hεR
  obtain ⟨P, hPdet, c, hc, hP⟩ := att_pipeline E Q hEdet hQdet
  -- the behaviour of one attempt
  have key : ∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ), w ≤ padLen n / 6 →
      α < hashModulus (padZ z) τ → β < hashModulus (padZ z) τ →
      (Outputs P blankTape (attWords z τ w α β) noSolutionWords ∨
        ∃ c, IsSolution z τ c ∧ Outputs P blankTape (attWords z τ w α β) (solutionWords c)) ∧
      (0 < n → (∃ c', IsSolution (padZ z) τ c' ∧ ∃ k ∈ correctKeys (padZ z) c' (attSplit l r n w) w,
          Survives (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β k) →
        scanLeft (padZ z) (attSplit l r n w) (hashModulus (padZ z) τ)
            (hashWindow (padZ z) τ) α β ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) →
        scanRight (padZ z) τ (attSplit l r n w) w (hashModulus (padZ z) τ)
            (hashWindow (padZ z) τ) α β ≤
          capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) →
        ¬ Outputs P blankTape (attWords z τ w α β) noSolutionWords) := by
    intro n z τ w α β hw hα hβ
    obtain ⟨oE, hoE, hcases, hnoab⟩ := hEspec n z τ w α β hw hα hβ
    obtain ⟨g1, -, hg1⟩ := hEcost _ (const_env (instanceBits z τ))
    have hTE := hg1 n z τ (le_max_right _ _) w hw α hα β hβ
    have hPn := hP n z τ w α β oE _ hoE hTE
    rcases hcases with hab | ⟨LA, LB, hA, hB, hLA, hLB, rfl⟩
    · refine ⟨Or.inl (hPn.1 (Or.inl hab)).1, fun hn _ hs1 hs2 => ?_⟩
      exact absurd hab (hnoab hn hs1 hs2)
    by_cases hn : n = 0
    · exact ⟨Or.inl (hPn.1 (Or.inr hn)).1, fun h => absurd hn (by omega)⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hne : matchWords (padZ z) τ w (attSplit l r n w) LA LB ≠ abortWords := by
      intro h
      have := congrArg List.head? h
      simp [matchWords, instanceWords, abortWords] at this
    obtain ⟨g2, -, hg2⟩ := hQ _ (const_env (instanceBits (padZ z) τ))
    obtain ⟨hdisj, hcQ⟩ := hg2 (padLen n) (padLen_dvd n) (padLen_pos hn') (padZ z) τ
      (le_max_right _ _) w hw α hα β hβ LA LB hA hB
    rcases hdisj with ⟨a, ha, b, hb, c', hpf, hout⟩ | ⟨hno, hout⟩
    · have hPo := (hPn.2 hne hn' _ _ hout hcQ).1
      rw [take_sol] at hPo
      refine ⟨Or.inr ⟨trunc c', isSolution_trunc z τ c' (pf_sol hpf), hPo⟩, fun _ _ _ _ h => ?_⟩
      exact sol_ne_nosol _ (hPo.unique h)
    · have hPo := (hPn.2 hne hn' _ _ hout hcQ).1
      rw [take_nosol] at hPo
      refine ⟨Or.inl hPo, fun _ ⟨c', hc', k, hk, hsurv⟩ _ _ => ?_⟩
      exfalso
      obtain ⟨a, ha, hb, hka, hkb, hpf⟩ := correct_pair hc' hk
      apply hno
      refine ⟨a, (hA.2 a).2 ⟨ha, ?_⟩, boolVec c' - a, (hB.2 _).2 ⟨hb, ?_⟩, c', hpf⟩
      · rw [hka]; exact hsurv
      · rw [hkb]; exact hsurv
  refine ⟨P, hPdet, 6, fun n z τ w α β hw hα hβ => (key n z τ w α β hw hα hβ).1, ?_, ?_⟩
  · intro B hB
    have hξ4 : (ξ : ℝ) ≤ 1 / 4 := by linarith [hadm.1, hadm.2.1]
    obtain ⟨g1, hg1o, hg1⟩ := hEcost B hB
    obtain ⟨g2, hg2o, hg2⟩ := hQ _ (env_shift hB)
    obtain ⟨Cc, hCc, hcost⟩ := att_cost_bound (l := (l : ℝ)) (r := (r : ℝ)) hadm.1 hadm.2.1 hξR
      hlrR hεR
    set a : ℝ := 1 / 2 - (ξ : ℝ) / 9 + 2 * ((ε : ℝ) / 2) / 3 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    have hδ : (0 : ℝ) < 2 * (ε : ℝ) / 3 := by positivity
    obtain ⟨N, hN⟩ := SubE_Ff hc ha0 hCc hg1o hg2o hB _ hδ
    have hexp : a + 2 * (ε : ℝ) / 3 = 1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ) := by rw [ha]; ring
    refine ⟨1, N + 1, one_pos, ?_⟩
    intro n hn z τ hIB hMany w hw α hα β hβ
    rw [one_mul, ← hexp]
    have hn' : 0 < n := by omega
    have hFn := hN n (by omega)
    have hα' : α < hashModulus (padZ z) τ := hα
    have hβ' : β < hashModulus (padZ z) τ := hβ
    have hm2 : ((padLen n : ℕ) : ℝ) ≤ (n : ℝ) + 5 := by exact_mod_cast padLen_le n
    have hSnn := Sf_nonneg (a := a) hCc n
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    obtain ⟨oE, hoE, hcases, -⟩ := hEspec n z τ w α β hw hα' hβ'
    have hTE := hg1 n z τ hIB w hw α hα' β hβ'
    have hTE0 := costWithin_nonneg hTE
    have hPn := hP n z τ w α β oE _ hoE hTE
    have hcn := hcost n z hn' hMany w hw
    push_cast at hcn
    have hpm0 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ pmCost (padLen n) (l : ℝ) (r : ℝ) ((ε : ℝ) / 2)
        (density (padLen n) w) x y := fun x y hx hy => by
      unfold pmCost
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hx)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hy)
    have c1 : (0 : ℝ) ≤ (2 : ℝ) ^ (padLen n / 3) := by positivity
    have c2 := (Nat.cast_nonneg (α := ℝ) (leftHalf1 (padLen n) (attSplit l r n w)).card)
    have c3 := (Nat.cast_nonneg (α := ℝ) (leftHalf2 (padLen n) (attSplit l r n w)).card)
    have c4 := (Nat.cast_nonneg (α := ℝ) (rightHalf1 (padLen n) (attSplit l r n w) w).card)
    have c5 := (Nat.cast_nonneg (α := ℝ) (rightHalf2 (padLen n) (attSplit l r n w) w).card)
    have c6 := (Nat.cast_nonneg (α := ℝ) (capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z))))
    have c7 := (Nat.cast_nonneg (α := ℝ) (capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z))))
    have c8 := hpm0 _ _ c6 c7
    have hSa : Sf Cc a n = Cc * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 +
        2 * ((ε : ℝ) / 2) / 3) * n) := by rw [Sf, ha]
    have hsum : (2 : ℝ) ^ (padLen n / 3) +
        ((leftHalf1 (padLen n) (attSplit l r n w)).card : ℝ) +
        ((leftHalf2 (padLen n) (attSplit l r n w)).card : ℝ) +
        ((rightHalf1 (padLen n) (attSplit l r n w) w).card : ℝ) +
        ((rightHalf2 (padLen n) (attSplit l r n w) w).card : ℝ) +
        (capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) : ℝ) +
        (capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ) +
        pmCost (padLen n) (l : ℝ) (r : ℝ) ((ε : ℝ) / 2) (density (padLen n) w)
          (capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)))
          (capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z))) ≤ Sf Cc a n := by
      rw [hSa]; refine le_trans (le_of_eq ?_) hcn; unfold attSplit; ring
    have hTEle : (2 : ℝ) ^ g1 n * ((2 : ℝ) ^ (padLen n / 3) +
        ((leftHalf1 (padLen n) (attSplit l r n w)).card : ℝ) +
        ((leftHalf2 (padLen n) (attSplit l r n w)).card : ℝ) +
        ((rightHalf1 (padLen n) (attSplit l r n w) w).card : ℝ) +
        ((rightHalf2 (padLen n) (attSplit l r n w) w).card : ℝ) +
        (capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) : ℝ) +
        (capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ)) ≤
        (2 : ℝ) ^ g1 n * Sf Cc a n :=
      mul_le_mul_of_nonneg_left (by linarith only [hsum, c8]) (Real.rpow_nonneg (by norm_num) _)
    have hWn : (wordsLen (attWords z τ w α β) : ℝ) ≤ 3 * (B n : ℝ) + 3 * ((n : ℝ) + 5) + 7 := by
      have h1 := wordsLen_att z τ w α β hw hα hβ
      have h2 : (wordsLen (attWords z τ w α β) : ℝ) ≤
          3 * (instanceBits z τ : ℝ) + 3 * (padLen n : ℝ) + 7 := by exact_mod_cast h1
      have h3 : (instanceBits z τ : ℝ) ≤ B n := by exact_mod_cast hIB
      linarith only [h2, h3, hm2]
    have hg1p : (0 : ℝ) ≤ (2 : ℝ) ^ g1 n := Real.rpow_nonneg (by norm_num) _
    have hg2p : (0 : ℝ) ≤ (2 : ℝ) ^ g2 (padLen n) := Real.rpow_nonneg (by norm_num) _
    have hBn : (0 : ℝ) ≤ B n := Nat.cast_nonneg _
    have hW0 : (0 : ℝ) ≤ 3 * (B n : ℝ) + 3 * ((n : ℝ) + 5) + 7 := by linarith only [hBn, hnn]
    have hWW : (0 : ℝ) ≤ (wordsLen (attWords z τ w α β) : ℝ) := Nat.cast_nonneg _
    rcases hcases with hab | ⟨LA, LB, hA, hB, hLA, hLB, rfl⟩
    · have hc1 := (hPn.1 (Or.inl hab)).2
      subst hab
      have hL : ((abortWords.length : ℕ) : ℝ) = 1 := by simp [abortWords]
      rw [hL] at hc1
      have h5 := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 5 by linarith only [hnn]) hSnn
      have hX := xbound (TQ := 0) (L := 1) hSnn hg1p hg2p hnn hW0 (rfl : Df g1 g2 B n = _) hTEle
        (mul_nonneg hg2p (by linarith only [hSnn])) hWn (by linarith only [h5, hnn])
      refine hc1.mono (fin_lemma hc ha0 hCc (by linarith only [hTE0, hWW]) (by linarith only [hX])
        (by ring) hFn)
    · obtain ⟨hdisj, hcQ⟩ := hg2 (padLen n) (padLen_dvd n) (padLen_pos hn') (padZ z) τ
        (pad_env z τ hIB) w hw α hα' β hβ' LA LB hA hB
      obtain ⟨oQ, hout⟩ : ∃ oQ, Outputs Q blankTape
          (matchWords (padZ z) τ w (attSplit l r n w) LA LB) oQ := by
        rcases hdisj with ⟨_, _, _, _, _, _, h⟩ | ⟨_, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      have hTQ0 := costWithin_nonneg hcQ
      have hc2 := ((hPn.2 (abort_ne _ _ _ _ _ _) hn' oQ _ hout hcQ).2)
      have hlen := matchWords_length (padZ z) τ w (attSplit l r n w) LA LB
      have hLAR : (LA.length : ℝ) ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) := by
        exact_mod_cast hLA
      have hLBR : (LB.length : ℝ) ≤ capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) := by
        exact_mod_cast hLB
      have hpmLA := pmCost_mono (n := padLen n) (l := (l : ℝ)) (r := (r : ℝ)) (ε := (ε : ℝ) / 2)
        (s := density (padLen n) w) hLAR hLBR
      have hcapS : (capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) : ℝ) +
          (capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ) ≤ Sf Cc a n := by
        linarith only [hsum, c1, c2, c3, c4, c5, c8]
      have hlenR : ((matchWords (padZ z) τ w (attSplit l r n w) LA LB).length : ℝ) ≤
          (n : ℝ) + 11 + ((n : ℝ) + 5) * Sf Cc a n := by
        rw [hlen]; push_cast
        have hm0 : (0 : ℝ) ≤ (padLen n : ℝ) := Nat.cast_nonneg _
        have e1 : (padLen n : ℝ) * ((LA.length : ℝ) + (LB.length : ℝ)) ≤
            (padLen n : ℝ) * Sf Cc a n :=
          mul_le_mul_of_nonneg_left (by linarith only [hLAR, hLBR, hcapS]) hm0
        have e2 : (padLen n : ℝ) * Sf Cc a n ≤ ((n : ℝ) + 5) * Sf Cc a n :=
          mul_le_mul_of_nonneg_right hm2 hSnn
        linarith only [e1, e2, hm2]
      have hTQ : (2 : ℝ) ^ g2 (padLen n) * (1 + pmCost (padLen n) (l : ℝ) (r : ℝ) ((ε : ℝ) / 2)
          (density (padLen n) w) (LA.length : ℝ) (LB.length : ℝ)) ≤
          (2 : ℝ) ^ g2 (padLen n) * (1 + Sf Cc a n) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpmLA, hsum, c1, c2, c3, c4, c5, c6, c7])
          hg2p
      have hX := xbound hSnn hg1p hg2p hnn hW0 (rfl : Df g1 g2 B n = _) hTEle hTQ hWn hlenR
      have hL0 : (0 : ℝ) ≤ ((matchWords (padZ z) τ w (attSplit l r n w) LA LB).length : ℝ) :=
        Nat.cast_nonneg _
      refine hc2.mono (fin_lemma hc ha0 hCc (by linarith only [hTE0, hTQ0, hWW, hL0])
        (by linarith only [hX]) (by ring) hFn)
  · intro n hn z τ ⟨c0, hc0⟩
    set m := padLen n with hm
    have hm1 : n ≤ m := padLen_ge n
    have hm2 : m ≤ n + 5 := padLen_le n
    have hmpos : 0 < m := by omega
    have hc0' := isSolution_pad z τ c0 hc0
    obtain ⟨w, hw, hgood⟩ := good_layer_exists hadm.1 hadm.2.1 hξR hlrR (padLen_dvd n) hmpos
      (padZ z) τ (padC c0) hc0'
    have hsurv := (filter_survival hadm.1 hadm.2.1 hξR hlrR (padLen_dvd n) hmpos (padZ z) τ).2
      (padC c0) hc0' w hw hgood
    have hscan := att_scan_overflow_prob (padLen_dvd n) hmpos (padZ z) τ w (attSplit l r n w) hw
    refine ⟨w, hw, ?_⟩
    rw [pad_mod]
    set p := hashModulus (padZ z) τ
    have hp : 0 < p := by simp only [p, hashModulus]; positivity
    have h1 : hashProb p (fun α β => Outputs P blankTape (attWords z τ w α β) noSolutionWords) ≤
        hashProb p (fun α β => (¬ ∃ k ∈ correctKeys (padZ z) (padC c0)
            (splitPoint m l r (density m w)) w, Survives p (hashWindow (padZ z) τ) α β k) ∨
          (capLeft m (attSplit l r n w) (Nsum (padZ z)) <
              scanLeft (padZ z) (attSplit l r n w) p (hashWindow (padZ z) τ) α β ∨
            capRight m (attSplit l r n w) w (Nsum (padZ z)) <
              scanRight (padZ z) τ (attSplit l r n w) w p (hashWindow (padZ z) τ) α β)) := by
      apply hp_mono
      intro α β hα hβ hno
      by_contra hcon
      push Not at hcon
      obtain ⟨hS, hL, hR⟩ := hcon
      exact (key n z τ w α β hw hα hβ).2 (by omega) ⟨padC c0, hc0', hS⟩ hL hR hno
    have h2 := hp_or p (fun α β => ¬ ∃ k ∈ correctKeys (padZ z) (padC c0)
            (splitPoint m l r (density m w)) w, Survives p (hashWindow (padZ z) τ) α β k)
      (fun α β => capLeft m (attSplit l r n w) (Nsum (padZ z)) <
              scanLeft (padZ z) (attSplit l r n w) p (hashWindow (padZ z) τ) α β ∨
            capRight m (attSplit l r n w) w (Nsum (padZ z)) <
              scanRight (padZ z) τ (attSplit l r n w) w p (hashWindow (padZ z) τ) α β)
    rw [hp_not hp] at h2
    have h3 := prob_numeric (by omega : 6 ≤ n) hm1 hm2
    have h4 : 1 / ((m : ℝ) / 3 + 3) ≤ hashProb p (fun α β => ∃ k ∈ correctKeys (padZ z) (padC c0)
            (splitPoint m l r (density m w)) w, Survives p (hashWindow (padZ z) τ) α β k) := by
      have : ((padLen n : ℕ) : ℝ) = (m : ℝ) := rfl
      simpa [this] using hsurv
    linarith
