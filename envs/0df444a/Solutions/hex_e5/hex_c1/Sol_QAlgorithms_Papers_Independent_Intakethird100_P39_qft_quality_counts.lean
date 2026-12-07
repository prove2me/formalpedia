-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.qft_quality_counts
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:31:24.751043+00:00
-- url     : https://prove2.me/submissions/7aed5728-04ed-45d1-8309-d5885d821241

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P39

def p39w (Fq : ℝ) (Fc : ℕ → ℝ) (s : BlockStep) : ℝ :=
  match s with
  | .fourier _ _ => Fq
  | .phaseSwap _ _ j => Fc j
  | .truncatedPhaseSwap _ _ j _ => Fc j
  | .swap _ _ => Fc 3

lemma p39_insertion (Fq : ℝ) (Fc : ℕ → ℝ) (m t : ℕ) :
    ((qftInsertion m t).map (p39w Fq Fc)).prod =
      (∏ i ∈ Finset.range t, Fc (i + 1)) * Fq := by
  simp only [qftInsertion, List.map_append, List.prod_append, List.map_reverse,
    List.prod_reverse, List.map_map, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  congr 1

lemma p39_assembly (Fq : ℝ) (Fc : ℕ → ℝ) (m n : ℕ) :
    ((qftAssembly m (n + 1)).map (p39w Fq Fc)).prod =
      Fq ^ (n + 1) * ∏ i ∈ Finset.range n, Fc (i + 1) ^ (n - i) := by
  induction n with
  | zero =>
    simp [qftAssembly, p39_insertion]
  | succ n ih =>
    have h : qftAssembly m (n + 1 + 1) = qftAssembly m (n + 1) ++ qftInsertion m (n + 1) := by
      rw [qftAssembly, qftAssembly, List.range_succ, List.flatMap_append]; simp
    rw [h, List.map_append, List.prod_append, ih, p39_insertion, Finset.prod_range_succ,
      Finset.prod_range_succ]
    have e : ∀ i ∈ Finset.range n, Fc (i + 1) ^ (n + 1 - i) = Fc (i + 1) ^ (n - i) * Fc (i + 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib]
    simp only [show n + 1 - n = 1 by omega, pow_one]
    ring

lemma p39_icc (Fc : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (n + 1 - 1), Fc j ^ (n + 1 - j) =
      ∏ i ∈ Finset.range n, Fc (i + 1) ^ (n - i) := by
  rw [Nat.add_sub_cancel]
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_comm 1 i, show n + 1 - (i + 1) = n - i by omega]

lemma p39_mem (m k : ℕ) (s : BlockStep) (h : s ∈ qftAssembly m k) :
    s = .fourier 0 m ∨ ∃ o j, s = .phaseSwap o m j := by
  simp only [qftAssembly, qftInsertion, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_reverse, List.mem_singleton] at h
  obtain ⟨_, _, ⟨a, _, rfl⟩ | rfl⟩ := h
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl

theorem solution (Fq : ℝ) (Fc : ℕ → ℝ) (T TR : ℝ)
    (hT : 0 ≤ T) (hTR : 0 < TR)
    (hFq : Fq ∈ Set.Icc (-1) 1) (hFc : ∀ j, Fc j ∈ Set.Icc (-1) 1) :
    (∀ m k : ℕ, 2 ≤ m → 2 ≤ k →
      blockQuality Fq Fc T TR (qftAssembly m k) =
        Fq ^ k * (∏ j ∈ Finset.Icc 1 (k - 1), Fc j ^ (k - j)) *
          Real.exp (-T / TR)) ∧
    (∀ (k : ℕ) (F5 F1 F2 F3 : ℝ), 2 ≤ k →
      F5 ∈ Set.Icc (-1) 1 → F1 ∈ Set.Icc (-1) 1 →
      F2 ∈ Set.Icc (-1) 1 → F3 ∈ Set.Icc (-1) 1 →
      blockQuality F5 (fun j => if j = 1 then F1 else if j = 2 then F2 else F3)
        T TR (truncatedQftAssembly 5 (2 * k) 10) =
        F5 ^ (2 * k) * F1 ^ (2 * k - 1) * F2 ^ (2 * k - 2) *
          F3 ^ (Nat.choose (2 * k) 2 - (4 * k - 3)) * Real.exp (-T / TR)) := by
  have bq : ∀ (a : ℝ) (f : ℕ → ℝ) c, blockQuality a f T TR c =
      (c.map (p39w a f)).prod * Real.exp (-T / TR) := by
    intro a f c; rfl
  refine ⟨fun m k _ hk => ?_, fun k F5 F1 F2 F3 hk _ _ _ _ => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [bq, p39_assembly, p39_icc]
  · set G : ℕ → ℝ := fun j => if j = 1 then F1 else if j = 2 then F2 else F3 with hG
    have hmap : (truncatedQftAssembly 5 (2 * k) 10).map (p39w F5 G) =
        (qftAssembly 5 (2 * k)).map (p39w F5 G) := by
      rw [truncatedQftAssembly, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      rcases p39_mem _ _ s hs with rfl | ⟨o, j, rfl⟩
      · rfl
      · simp only [Function.comp, truncateBlockStep]
        split_ifs with h
        · simp only [p39w, hG]
          have : 3 ≤ j := by
            by_contra h'
            interval_cases j <;> simp at h
          simp [show j ≠ 1 by omega, show j ≠ 2 by omega]
        · rfl
    obtain ⟨p, hp⟩ : ∃ p, 2 * k = p + 4 := ⟨2 * k - 4, by omega⟩
    rw [bq, hmap, hp, p39_assembly, show 4 * k - 3 = 2 * (p + 4) - 3 by omega,
      show p + 4 - 1 = p + 3 by omega, show p + 4 - 2 = p + 2 by omega]
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hrest : ∀ i ∈ Finset.range (p + 1), G (i + 1 + 1 + 1) ^ (p + 3 - (i + 1 + 1)) =
        F3 ^ (p + 1 - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hG, show p + 3 - (i + 1 + 1) = p + 1 - i by omega]
      simp
    rw [Finset.prod_congr rfl hrest, Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i ∈ Finset.range (p + 1), (p + 1 - i) =
        Nat.choose (p + 4) 2 - (2 * (p + 4) - 3) := by
      have h1 := Finset.sum_range_reflect (fun i => i + 1) (p + 1)
      have h2 := Finset.sum_range_id_mul_two (p + 2)
      rw [Finset.sum_range_succ'] at h2
      have h3 : ∑ i ∈ Finset.range (p + 1), (p + 1 - i) = ∑ i ∈ Finset.range (p + 1), (i + 1) := by
        rw [← h1]
        exact Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi; omega
      rw [Nat.choose_two_right, h3]
      have h4 : (p + 4) * (p + 4 - 1) = (p + 2) * (p + 2 - 1) + 2 * (2 * (p + 4) - 3) := by
        rw [show p + 4 - 1 = p + 3 by omega, show p + 2 - 1 = p + 1 by omega]
        rw [show 2 * (p + 4) - 3 = 2 * p + 5 by omega]; ring
      rw [h4, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega
    rw [hs]
    simp only [hG]
    norm_num
    ring
