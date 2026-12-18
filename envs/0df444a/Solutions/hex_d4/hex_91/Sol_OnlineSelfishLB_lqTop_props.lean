-- Prove2me | solution 1 for OnlineSelfishLB.lqTop_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:19:29.136488+00:00
-- url     : https://prove2.me/submissions/c9a1a3be-9af1-4c39-bdbe-ec9f23c4999c

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible
import Theorems.hex_c1.hex_33.Thm_OnlineSelfishLB_lemma_18
import Theorems.hex_7d.hex_04.Thm_OnlineSelfishLB_lemma_8

-- ===== Solutions.Work.CertA =====
section
open OnlineSelfishLB Finset

namespace CMProof

/-! ## Exponents of rounded speeds -/

theorem two_zpow_pos' (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z

theorem roundSpeed_eq (s : ℝ) : roundSpeed s = (2 : ℝ) ^ Int.log 2 s := rfl

theorem roundSpeed_pos (s : ℝ) : 0 < roundSpeed s := two_zpow_pos' _

theorem roundSpeed_le {s : ℝ} (hs : 0 < s) : roundSpeed s ≤ s := by
  have := Int.zpow_log_le_self (b := 2) (by norm_num) hs
  simpa [roundSpeed] using this

theorem lt_two_roundSpeed (s : ℝ) : s < 2 * roundSpeed s := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) s
  rw [zpow_add_one₀ (by norm_num)] at this
  simp only [Nat.cast_ofNat] at this
  rw [roundSpeed]; linarith

/-- `2^x ≤ s ↔ x ≤ log₂ s`. -/
theorem zpow_le_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : (2 : ℝ) ^ x ≤ s ↔ x ≤ Int.log 2 s := by
  have := Int.zpow_le_iff_le_log (b := 2) (by norm_num) (x := x) hs
  simpa using this

/-- `s ≤ 2^x ↔ clog₂ s ≤ x`. -/
theorem le_zpow_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : s ≤ (2 : ℝ) ^ x ↔ Int.clog 2 s ≤ x := by
  have := Int.le_zpow_iff_clog_le (b := 2) (by norm_num) (x := x) hs
  simpa using this

theorem zpow_le_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y ↔ x ≤ y :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem zpow_lt_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x < (2 : ℝ) ^ y ↔ x < y :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

variable {m : ℕ}

/-- Exponent of the rounded speed of machine `i`. -/
noncomputable def ex (b : Fin m → ℝ) (i : Fin m) : ℤ := Int.log 2 (b i)

/-- Exponent of the rounded top speed. -/
noncomputable def topEx (b : Fin m → ℝ) : ℤ := Int.log 2 (⨆ i, b i)

theorem roundSpeed_b (b : Fin m → ℝ) (i : Fin m) : roundSpeed (b i) = (2 : ℝ) ^ ex b i := rfl

theorem topSpeed_eq (b : Fin m → ℝ) : topSpeed b = (2 : ℝ) ^ topEx b := rfl

theorem exists_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, b i0 = ⨆ i, b i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciSup_of_finite

theorem le_sup_b (b : Fin m → ℝ) (i : Fin m) : b i ≤ ⨆ i, b i :=
  le_ciSup (Finite.bddAbove_range b) i

theorem ex_le_top (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : ex b i ≤ topEx b :=
  Int.log_mono_right (hb i) (le_sup_b b i)

theorem exists_ex_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, ex b i0 = topEx b := by
  obtain ⟨i0, h⟩ := exists_top hm b
  exact ⟨i0, by simp [ex, topEx, h]⟩

theorem sup_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) : 0 < ⨆ i, b i := by
  obtain ⟨i0, h⟩ := exists_top hm b
  rw [← h]; exact hb i0

/-- `b i < 2^(ex i + 1)`. -/
theorem b_lt (b : Fin m → ℝ) (i : Fin m) : b i < (2 : ℝ) ^ (ex b i + 1) := by
  have := lt_two_roundSpeed (b i)
  rw [zpow_add_one₀ (by norm_num), roundSpeed_b] at *
  linarith

theorem two_ex_le (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : (2 : ℝ) ^ ex b i ≤ b i :=
  roundSpeed_le (hb i)

theorem sup_lt (b : Fin m → ℝ) : (⨆ i, b i) < (2 : ℝ) ^ (topEx b + 1) := by
  have := lt_two_roundSpeed (⨆ i, b i)
  rw [zpow_add_one₀ (by norm_num)]
  simp only [roundSpeed] at this
  unfold topEx; linarith

theorem groupSpeed_eq (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k = (2 : ℝ) ^ (topEx b - ((k - 1 : ℕ) : ℤ)) := by
  rw [groupSpeed, topSpeed_eq, zpow_sub₀ (by norm_num)]
  simp

theorem groupSpeed_pos (b : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed b k := by
  rw [groupSpeed_eq]; exact two_zpow_pos' _

theorem mem_feasibleSet (b : Fin m → ℝ) (k : ℕ) (i : Fin m) :
    i ∈ feasibleSet b k ↔ topEx b - ((k - 1 : ℕ) : ℤ) ≤ ex b i := by
  unfold feasibleSet
  simp only [mem_filter, mem_univ, true_and]
  rw [groupSpeed_eq, roundSpeed_b, zpow_le_zpow_iff']

theorem levelCap_eq (b : Fin m → ℝ) (k : ℕ) :
    levelCap b k = ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i := rfl

theorem levelCap_nonneg (b : Fin m → ℝ) (k : ℕ) : 0 ≤ levelCap b k :=
  Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)

/-- The level cap contains a machine of rounded speed `2^E`, hence `r_k ≤ 2^E ≤ S_k`. -/
theorem top_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    (2 : ℝ) ^ topEx b ≤ levelCap b k := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  have hmem : i0 ∈ feasibleSet b k := by
    rw [mem_feasibleSet, h0]; omega
  rw [levelCap_eq, ← h0]
  exact Finset.single_le_sum (f := fun i => (2 : ℝ) ^ ex b i)
    (fun i _ => (two_zpow_pos' _).le) hmem

theorem groupSpeed_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k ≤ levelCap b k := by
  refine le_trans ?_ (top_le_levelCap hm b k)
  rw [groupSpeed_eq, zpow_le_zpow_iff']; omega

/-! ## The certificate test: monotonicity in `T`, domination, shift -/

theorem certOK_mono_T (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l < j, 0 ≤ p l)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') (h : certOK b p j T) : certOK b p j T' := by
  obtain ⟨h0, hk⟩ := h
  refine ⟨fun l hl => le_trans (h0 l hl)
      (mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b 1).le), ?_⟩
  intro k hk1 hkK
  have hsub : (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l) ⊆
      (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) := by
    intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    refine ⟨hl.1, lt_of_le_of_lt ?_ hl.2⟩
    exact mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b _).le
  calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l
      ≤ ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro l hl _
        simp only [mem_filter, mem_range] at hl
        exact hp l hl.1
    _ ≤ T * levelCap b k := hk k hk1 hkK
    _ ≤ T' * levelCap b k := mul_le_mul_of_nonneg_right hTT (levelCap_nonneg b k)

/-- Domination: raising rounded speeds keeps the test passing. -/
theorem certOK_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (h : certOK b p j T) : certOK b' p j T := by
  obtain ⟨h0, hk⟩ := h
  have hE : topEx b ≤ topEx b' := by
    obtain ⟨i0, h0'⟩ := exists_ex_top hm b
    rw [← h0']; exact le_trans (hex i0) (ex_le_top b' hb' i0)
  have hg1 : groupSpeed b 1 ≤ groupSpeed b' 1 := by
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (h0 l hl) (mul_le_mul_of_nonneg_right hg1 hT), ?_⟩
  intro k hk1 hkK
  set d := topEx b' - topEx b with hd
  by_cases hkd : (k : ℤ) ≤ d
  · -- every earlier job is at most `r_1 T ≤ r'_{k+1} T`: the sum is empty
    have hempty : (range j).filter (fun l => groupSpeed b' (k + 1) * T < p l) = ∅ := by
      ext l
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hl
      refine le_trans (h0 l hl) (mul_le_mul_of_nonneg_right ?_ hT)
      rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']
      push_cast; omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hT (levelCap_nonneg b' k)
  · push Not at hkd
    set k' := k - d.toNat with hk'
    have hk'1 : 1 ≤ k' := by omega
    have hg : groupSpeed b' (k + 1) = groupSpeed b (k' + 1) := by
      rw [groupSpeed_eq, groupSpeed_eq]; congr 1; push_cast; omega
    have hcap : levelCap b k' ≤ levelCap b' k := by
      rw [levelCap_eq, levelCap_eq]
      calc ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b i
          ≤ ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b' i :=
            Finset.sum_le_sum (fun i _ => (zpow_le_zpow_iff' _ _).mpr (hex i))
        _ ≤ ∑ i ∈ feasibleSet b' k, (2 : ℝ) ^ ex b' i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_feasibleSet] at hi ⊢
              have := hex i
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    rw [hg]
    calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k' + 1) * T < p l), p l
        ≤ T * levelCap b k' := hk k' hk'1 (by omega)
      _ ≤ T * levelCap b' k := mul_le_mul_of_nonneg_left hcap hT

/-- Shifting every exponent by `a` rescales the test by `2^a`. -/
theorem certOK_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) : certOK b' p j T ↔ certOK b p j ((2 : ℝ) ^ a * T) := by
  have hE : topEx b' = topEx b + a := by
    apply le_antisymm
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b'
      rw [← h0, hex i0]; have := ex_le_top b hb i0; omega
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b
      rw [← h0]; have := ex_le_top b' hb' i0; rw [hex i0] at this; omega
  have hg : ∀ k, groupSpeed b' k * T = groupSpeed b k * ((2 : ℝ) ^ a * T) := by
    intro k
    rw [groupSpeed_eq, groupSpeed_eq, ← mul_assoc, ← zpow_add₀ (by norm_num), hE]
    congr 2; ring
  have hfs : ∀ k, feasibleSet b' k = feasibleSet b k := by
    intro k; ext i
    rw [mem_feasibleSet, mem_feasibleSet, hE, hex i]; omega
  have hcap : ∀ k, T * levelCap b' k = (2 : ℝ) ^ a * T * levelCap b k := by
    intro k
    rw [levelCap_eq, levelCap_eq, hfs, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hex i, zpow_add₀ (by norm_num)]; ring
  unfold certOK
  simp only [hg, hcap]

/-! ## The least passing exponent -/

theorem certOK_large (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hbig : ∀ l < j, p l ≤ groupSpeed b (numGroups m) * T) : certOK b p j T := by
  have hgK : ∀ k, 1 ≤ k → k ≤ numGroups m → groupSpeed b (numGroups m) ≤ groupSpeed b k := by
    intro k hk hkK
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (hbig l hl) (mul_le_mul_of_nonneg_right
    (hgK 1 le_rfl (by unfold numGroups; omega)) hT), ?_⟩
  intro k hk1 hkK
  have hempty : (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) = ∅ := by
    ext l
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hl
    exact le_trans (hbig l hl) (mul_le_mul_of_nonneg_right (hgK (k + 1) (by omega) hkK) hT)
  rw [hempty, Finset.sum_empty]
  exact mul_nonneg hT (levelCap_nonneg b k)

/-- The set of passing exponents. -/
def zset (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : Set ℤ := {z : ℤ | certOK b p j ((2 : ℝ) ^ z)}

theorem zset_nonempty (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    (zset b p j).Nonempty := by
  set M := ∑ l ∈ range j, |p l| with hM
  have hg := groupSpeed_pos b (numGroups m)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpos : 0 < (M + 1) / groupSpeed b (numGroups m) := div_pos (by linarith) hg
  set z := Int.clog 2 ((M + 1) / groupSpeed b (numGroups m)) with hz
  have hz' := (le_zpow_iff hpos z).mpr le_rfl
  refine ⟨z, certOK_large hm b p j _ (two_zpow_pos' z).le ?_⟩
  intro l hl
  have h1 : p l ≤ M := by
    calc p l ≤ |p l| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun l => |p l|) (fun l _ => abs_nonneg _)
          (mem_range.mpr hl)
  rw [div_le_iff₀ hg] at hz'
  linarith

theorem zset_bddBelow (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) :
    BddBelow (zset b p j) := by
  refine ⟨Int.clog 2 (p 0 / groupSpeed b 1), ?_⟩
  intro z hz
  have h := hz.1 0 hj
  have hg := groupSpeed_pos b 1
  rw [← le_zpow_iff (div_pos hp0 hg), div_le_iff₀ hg]
  linarith

theorem certZ_mem (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp0 : 0 < p 0) : certOK b p j ((2 : ℝ) ^ certZ b p j) :=
  Int.csInf_mem (zset_nonempty hm b p j) (zset_bddBelow b p j hj hp0)

theorem certZ_le (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) (z : ℤ)
    (hz : certOK b p j ((2 : ℝ) ^ z)) : certZ b p j ≤ z :=
  csInf_le (zset_bddBelow b p j hj hp0) hz

theorem certOK_iff_le (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) (z : ℤ) :
    certOK b p j ((2 : ℝ) ^ z) ↔ certZ b p j ≤ z := by
  have hp0 : 0 < p 0 := hp 0 hj
  constructor
  · exact certZ_le b p j hj hp0 z
  · intro h
    exact certOK_mono_T b p j (fun l hl => (hp l hl).le) (two_zpow_pos' _).le
      ((zpow_le_zpow_iff' _ _).mpr h) (certZ_mem hm b p j hj hp0)

theorem certZ_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) : certZ b' p j ≤ certZ b p j := by
  apply certZ_le b' p j hj (hp 0 hj)
  exact certOK_dom hm b b' hb hb' hex p j (two_zpow_pos' _).le
    (certZ_mem hm b p j hj (hp 0 hj))

theorem certZ_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) : certZ b' p j = certZ b p j - a := by
  have key : ∀ z : ℤ, certOK b' p j ((2 : ℝ) ^ z) ↔ certOK b p j ((2 : ℝ) ^ (z + a)) := by
    intro z
    rw [certOK_shift hm b b' hb hb' a hex p j, ← zpow_add₀ (by norm_num), add_comm a z]
  apply le_antisymm
  · rw [← certOK_iff_le hm b' p j hj hp, key, sub_add_cancel]
    exact certZ_mem hm b p j hj (hp 0 hj)
  · have h := certZ_mem hm b' p j hj (hp 0 hj)
    rw [key, certOK_iff_le hm b p j hj hp] at h
    omega

/-! ## Levels and feasible sets as exponent thresholds -/

theorem numGroups_pos (m : ℕ) : 1 ≤ numGroups m := by unfold numGroups; omega

theorem jobLevel_spec (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) :
    ((jobLevel b ((2 : ℝ) ^ z) p : ℕ) : ℤ) =
      max 1 (min (numGroups m : ℤ) (topEx b + 1 + z - Int.clog 2 p)) := by
  have hP : ∀ k : ℕ, p ≤ groupSpeed b k * (2 : ℝ) ^ z ↔
      Int.clog 2 p ≤ topEx b - ((k - 1 : ℕ) : ℤ) + z := by
    intro k
    rw [groupSpeed_eq, ← zpow_add₀ (by norm_num), le_zpow_iff hp]
  set t := topEx b + 1 + z - Int.clog 2 p with ht
  set K := numGroups m with hK
  have hK1 : 1 ≤ K := numGroups_pos m
  unfold jobLevel
  set G := Nat.findGreatest (fun k => p ≤ groupSpeed b k * (2 : ℝ) ^ z) K with hG
  have hGval : (G : ℤ) = if 1 ≤ t then min (K : ℤ) t else 0 := by
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1]
      have : G = (min (K : ℤ) t).toNat := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, ?_, ?_⟩
        · intro _
          rw [hP]; omega
        · intro n hn hnK
          rw [hP]; omega
      rw [this]; omega
    · rw [if_neg h1]
      have : G = 0 := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, by simp, ?_⟩
        intro n hn hnK
        rw [hP]; omega
      rw [this]; simp
  have : ((max 1 G : ℕ) : ℤ) = max 1 (G : ℤ) := by push_cast; rfl
  rw [this, hGval]
  split_ifs with h1 <;> omega

/-- Feasible set of a job of size `p` under the guess `2^z`: the machines whose exponent is at
least `max(E + 1 − K, min(E, clog₂ p − z))`. -/
theorem mem_fs_level (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b ((2 : ℝ) ^ z) p) ↔
      max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 p - z)) ≤ ex b i := by
  rw [mem_feasibleSet]
  have h := jobLevel_spec b z p hp
  have hK1 := numGroups_pos m
  have hL1 : 1 ≤ jobLevel b ((2 : ℝ) ^ z) p := by
    unfold jobLevel; exact le_max_left _ _
  have : (((jobLevel b ((2 : ℝ) ^ z) p) - 1 : ℕ) : ℤ) = (jobLevel b ((2 : ℝ) ^ z) p : ℤ) - 1 := by
    omega
  rw [this, h]
  constructor <;> intro hh <;> omega

theorem jobLevel_zero (b : Fin m → ℝ) (p : ℝ) (hp : 0 < p) : jobLevel b 0 p = 1 := by
  unfold jobLevel
  have : Nat.findGreatest (fun k => p ≤ groupSpeed b k * 0) (numGroups m) = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro n _ _
    simp [hp]
  rw [this]; rfl

theorem mem_fs_one (b : Fin m → ℝ) (i : Fin m) :
    i ∈ feasibleSet b 1 ↔ topEx b ≤ ex b i := by
  rw [mem_feasibleSet]; simp

/-! ## Thresholds and shares -/

theorem log_zpow_mul (a : ℤ) {x : ℝ} (hx : 0 < x) :
    Int.log 2 ((2 : ℝ) ^ a * x) = Int.log 2 x + a := by
  have hx' : 0 < (2 : ℝ) ^ a * x := mul_pos (two_zpow_pos' a) hx
  have key : ∀ k : ℤ, k ≤ Int.log 2 ((2 : ℝ) ^ a * x) ↔ k - a ≤ Int.log 2 x := by
    intro k
    rw [← zpow_le_iff hx', ← zpow_le_iff hx, zpow_sub₀ (by norm_num),
      div_le_iff₀ (two_zpow_pos' a), mul_comm]
  apply le_antisymm
  · have := (key _).mp le_rfl; omega
  · have := (key (Int.log 2 x + a)).mpr (by omega); exact this

/-- The exponent threshold of job `j`. -/
noncomputable def thr (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - certZ b p j))

theorem thr_le_top (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : thr b p j ≤ topEx b := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem mem_fs_cert (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b (certLam b p j) (p j)) ↔ thr b p j ≤ ex b i := by
  unfold certLam thr
  by_cases hj : j = 0
  · simp only [hj, if_true]
    rw [jobLevel_zero b _ (hj ▸ hpj), mem_fs_one]
  · simp only [hj, if_false]
    exact mem_fs_level b _ _ hpj i

/-- The feasible machines above an exponent threshold. -/
noncomputable def fsT (b : Fin m → ℝ) (θ : ℤ) : Finset (Fin m) := univ.filter (fun i => θ ≤ ex b i)

theorem fs_cert_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    feasibleSet b (jobLevel b (certLam b p j) (p j)) = fsT b (thr b p j) := by
  ext i; rw [mem_fs_cert b p j hpj]; simp [fsT]

/-- Total rounded speed above a threshold. -/
noncomputable def capT (b : Fin m → ℝ) (θ : ℤ) : ℝ := ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i

theorem capT_pos (hm : 0 < m) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) : 0 < capT b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  apply Finset.sum_pos (fun i _ => two_zpow_pos' _)
  exact ⟨i0, by simp [fsT]; omega⟩

theorem certFrac_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    certFrac b p j i =
      if thr b p j ≤ ex b i then (2 : ℝ) ^ ex b i / capT b (thr b p j) else 0 := by
  unfold certFrac propShare
  rw [fs_cert_eq b p j hpj]
  simp only [fsT, mem_filter, mem_univ, true_and]
  rfl

theorem certFrac_nonneg (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    0 ≤ certFrac b p j i := by
  rw [certFrac_eq b p j hpj]
  split_ifs
  · exact div_nonneg (two_zpow_pos' _).le
      (Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le))
  · exact le_rfl

theorem certFrac_sum (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    ∑ i, certFrac b p j i = 1 := by
  simp_rw [certFrac_eq b p j hpj]
  rw [← Finset.sum_filter]
  have : univ.filter (fun i => thr b p j ≤ ex b i) = fsT b (thr b p j) := rfl
  rw [this, ← Finset.sum_div]
  exact div_self (capT_pos hm b _ (thr_le_top b p j)).ne'

/-! ## Dependence on the earlier sizes only -/

theorem certOK_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) (T : ℝ) :
    certOK b p j T ↔ certOK b q j T := by
  unfold certOK
  have hs : ∀ k, ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l =
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < q l), q l := by
    intro k
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    rw [h l (mem_range.mp hl)]
  simp only [hs]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => h l hl ▸ h0 l hl, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => (h l hl).symm ▸ h0 l hl, h1⟩

theorem certZ_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) :
    certZ b p j = certZ b q j := by
  unfold certZ
  congr 1
  ext z
  exact certOK_congr b p q j h _

theorem thr_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    thr b p j = thr b q j := by
  unfold thr
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

theorem certFrac_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    certFrac b p j = certFrac b q j := by
  unfold certFrac certLam
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

/-! ## Machine-side monotonicity of one job's share -/

theorem topEx_mono (hm : 0 < m) (b b' : Fin m → ℝ) (hb' : ∀ i, 0 < b' i)
    (hex : ∀ i, ex b i ≤ ex b' i) : topEx b ≤ topEx b' := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  rw [← h0]; exact le_trans (hex i0) (ex_le_top b' hb' i0)

theorem certFrac_machine_mono (hm : 0 < m) (β β' : Fin m → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (istar : Fin m) (a : ℤ) (ha : 0 ≤ a)
    (hs : ex β' istar = ex β istar + a) (ho : ∀ i, i ≠ istar → ex β' i = ex β i)
    (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l ≤ j, 0 < p l) :
    certFrac β p j istar ≤ certFrac β' p j istar := by
  have hpj : 0 < p j := hp j le_rfl
  have hdom : ∀ i, ex β i ≤ ex β' i := by
    intro i; by_cases hi : i = istar
    · subst hi; omega
    · rw [ho i hi]
  have hE := topEx_mono hm β β' hβ' hdom
  have hEcase : ex β' istar = topEx β' ∨ topEx β' = topEx β := by
    by_cases h : ex β' istar = topEx β'
    · exact Or.inl h
    · right
      obtain ⟨i0, h0⟩ := exists_ex_top hm β'
      have hi0 : i0 ≠ istar := by rintro rfl; exact h h0
      have := ex_le_top β hβ i0
      rw [ho i0 hi0] at h0
      omega
  have hK := numGroups_pos m
  -- bounds on the new exponent
  have hz : 0 < j → certZ β' p j ≤ certZ β p j ∧ certZ β p j - a ≤ certZ β' p j := by
    intro hj
    have hpl : ∀ l < j, 0 < p l := fun l hl => hp l hl.le
    refine ⟨certZ_dom hm β β' hβ hβ' hdom p j hj hpl, ?_⟩
    set γ : Fin m → ℝ := fun i => (2 : ℝ) ^ a * β i with hγ
    have hγpos : ∀ i, 0 < γ i := fun i => mul_pos (two_zpow_pos' a) (hβ i)
    have hexγ : ∀ i, ex γ i = ex β i + a := fun i => log_zpow_mul a (hβ i)
    have h1 := certZ_shift hm β γ hβ hγpos a hexγ p j hj hpl
    have h2 := certZ_dom hm β' γ hβ' hγpos (fun i => by
      rw [hexγ i]; by_cases hi : i = istar
      · subst hi; omega
      · rw [ho i hi]; omega) p j hj hpl
    omega
  have hthr : thr β p j ≤ thr β' p j := by
    unfold thr
    by_cases hj : j = 0
    · simp [hj, hE]
    · simp only [hj, if_false]
      have := (hz (Nat.pos_of_ne_zero hj)).1
      omega
  have hmem : thr β p j ≤ ex β istar → thr β' p j ≤ ex β' istar := by
    intro h
    have htop := thr_le_top β' p j
    rcases hEcase with h1 | h1
    · omega
    · unfold thr at h ⊢
      by_cases hj : j = 0
      · simp only [hj, if_true] at h ⊢; omega
      · simp only [hj, if_false] at h ⊢
        have := (hz (Nat.pos_of_ne_zero hj)).2
        omega
  by_cases hin : thr β p j ≤ ex β istar
  · have hin' := hmem hin
    rw [certFrac_eq β p j hpj, certFrac_eq β' p j hpj, if_pos hin, if_pos hin']
    set C := capT β (thr β p j) with hC
    set C' := capT β' (thr β' p j) with hC'
    have hm1 : istar ∈ fsT β (thr β p j) := by simp [fsT]; exact hin
    have hm2 : istar ∈ fsT β' (thr β' p j) := by simp [fsT]; exact hin'
    have hCsplit : C = (2 : ℝ) ^ ex β istar +
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      rw [hC, capT]; exact (Finset.add_sum_erase _ _ hm1).symm
    have hC'split : C' = (2 : ℝ) ^ ex β' istar +
        ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i := by
      rw [hC', capT]; exact (Finset.add_sum_erase _ _ hm2).symm
    have hrest : ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i ≤
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      calc ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i
          = ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_congr rfl; intro i hi
            rw [ho i (Finset.ne_of_mem_erase hi)]
        _ ≤ ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_erase, fsT, mem_filter, mem_univ, true_and] at hi ⊢
              refine ⟨hi.1, ?_⟩
              have := ho i hi.1
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    set A := (2 : ℝ) ^ ex β istar
    set A' := (2 : ℝ) ^ ex β' istar
    set R := ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i
    have hA : 0 < A := two_zpow_pos' _
    have hAA : A ≤ A' := (zpow_le_zpow_iff' _ _).mpr (hdom istar)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
    have hCpos : 0 < C := by rw [hCsplit]; linarith
    have hC'pos : 0 < C' := capT_pos hm β' _ (thr_le_top β' p j)
    rw [div_le_div_iff₀ hCpos hC'pos]
    have : C' ≤ A' + R := by rw [hC'split]; linarith
    rw [hCsplit]
    nlinarith
  · rw [certFrac_eq β p j hpj, if_neg hin]
    exact certFrac_nonneg β' p j hpj istar

/-! ## Job-side monotonicity: averages over shrinking feasible sets -/

theorem avg_anti (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (θ θ' : ℤ) (h : θ ≤ θ')
    (hpos : 0 < capT b θ') :
    (∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i) / capT b θ' ≤
      (∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i) / capT b θ := by
  have hsub : fsT b θ' ⊆ fsT b θ := by
    intro i hi; simp only [fsT, mem_filter, mem_univ, true_and] at hi ⊢; omega
  set μ := (2 : ℝ) ^ (-θ') with hμ
  have hμpos : 0 < μ := two_zpow_pos' _
  set N' := ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set W' := capT b θ'
  set NR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set WR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i
  have hN : ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i = NR + N' := (Finset.sum_sdiff hsub).symm
  have hW : capT b θ = WR + W' := (Finset.sum_sdiff hsub).symm
  have hN'le : N' ≤ μ * W' := by
    rw [show W' = ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [fsT, mem_filter, mem_univ, true_and] at hi
    have hbi : (2 : ℝ) ^ θ' ≤ b i :=
      le_trans ((zpow_le_zpow_iff' _ _).mpr hi) (two_ex_le b hb i)
    rw [div_le_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : 1 ≤ μ * b i := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hNRge : μ * WR ≤ NR := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_sdiff, fsT, mem_filter, mem_univ, true_and, not_le] at hi
    have hbi : b i < (2 : ℝ) ^ θ' :=
      lt_of_lt_of_le (b_lt b i) ((zpow_le_zpow_iff' _ _).mpr (by omega))
    rw [le_div_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : μ * b i ≤ 1 := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi.le hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hWR : 0 ≤ WR := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
  rw [hN, hW, div_le_div_iff₀ hpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hN'le hWR, mul_le_mul_of_nonneg_left hNRge hpos.le]

/-! ## The online algorithm: validity, law, expected loads, monotonicity -/

theorem extendSeq_snoc_lt {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) (l : ℕ) (hl : l < j) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) l = pre ⟨l, hl⟩ := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc, hl]

theorem extendSeq_snoc_last {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) j = t := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc]

theorem extendSeq_pos {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (l : ℕ) (hl : l < n) :
    0 < extendSeq p l := by
  unfold extendSeq; rw [dif_pos hl]; exact hp _

theorem certAlg_valid (hm : 0 < m) : IsValid (certAlg (m := m)) := by
  intro b hb j pre past hpre
  have hpj : 0 < extendSeq pre j := extendSeq_pos pre hpre j (by omega)
  exact ⟨fun i => certFrac_nonneg b _ j hpj i, certFrac_sum hm b _ j hpj⟩

theorem extendSeq_prefixOf {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (l : ℕ) (hl : l ≤ j.val) :
    extendSeq (prefixOf p j) l = extendSeq p l := by
  unfold extendSeq prefixOf
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem outcomeProb_cert {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) (ω : Fin n → Fin m) :
    outcomeProb (certAlg (m := m)) b p ω = roundProb (certX b p) ω := by
  unfold outcomeProb roundProb certX certAlg
  apply Finset.prod_congr rfl
  intro j _
  simp only
  rw [certFrac_congr b (extendSeq (prefixOf p j)) (extendSeq p) j.val
    (fun l hl => extendSeq_prefixOf p j l hl)]

theorem sum_prod_fact {n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem sum_prod_marg {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ j, ∑ i, x i j = 1)
    (j : Fin n) (i : Fin m) :
    ∑ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) = x i j := by
  have e : ∀ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) =
      ∏ k, (x (ω k) k * (if k = j then (if ω k = i then 1 else 0) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_prod_fact (fun k l => x l k * (if k = j then (if l = i then 1 else 0) else 1))]
  have e2 : ∀ k, ∑ l, x l k * (if k = j then (if l = i then 1 else 0) else 1) =
      if k = j then x i j else 1 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hx k]
  simp_rw [e2]
  rw [Finset.prod_ite_eq' univ j]
  simp

/-- Expected load of the independent rounding: `E[L_i] = ∑_j p_j x_ij`. -/
theorem expLoad_cert (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (certAlg (m := m)) b p i = ∑ j, p j * certX b p i j := by
  have hx : ∀ j, ∑ i, certX b p i j = 1 := fun j =>
    certFrac_sum hm b _ j.val (extendSeq_pos p hp j.val j.isLt)
  unfold expLoad
  simp_rw [outcomeProb_cert]
  unfold load roundProb
  have e : ∀ ω : Fin n → Fin m, (∏ k, certX b p (ω k) k) *
      ∑ j ∈ univ.filter (fun j => ω j = i), p j =
      ∑ j, p j * ((∏ k, certX b p (ω k) k) * (if ω j = i then 1 else 0)) := by
    intro ω
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_prod_marg _ hx j i]

theorem certAlg_machineMonotone (hm : 0 < m) : MachineMonotone (certAlg (m := m)) := by
  intro n p hp b hb i σ σ' hσ hσσ'
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  set β := Function.update b i σ with hβdef
  set β' := Function.update b i σ' with hβ'def
  have hβ : ∀ k, 0 < β k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β, hσ]
    · simp [β, hk, hb k]
  have hβ' : ∀ k, 0 < β' k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β', hσ']
    · simp [β', hk, hb k]
  rw [expLoad_cert hm β p hp i, expLoad_cert hm β' p hp i]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  unfold certX
  have hle : ex β i ≤ ex β' i := by
    unfold ex; simp only [β, β', Function.update_self]
    exact Int.log_mono_right hσ hσσ'
  apply certFrac_machine_mono hm β β' hβ hβ' i (ex β' i - ex β i) (by omega) (by ring)
  · intro k hk; simp [ex, β, β', hk]
  · intro l hl; exact extendSeq_pos p hp l (by omega)

theorem certAlg_jobMonotone (hm : 0 < m) : JobMonotone (certAlg (m := m)) := by
  intro b hb j pre hpre past t t' ht htt'
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  set q := extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) with hq
  set q' := extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ) with hq'
  have hqj : q j = t := extendSeq_snoc_last pre t
  have hq'j : q' j = t' := extendSeq_snoc_last pre t'
  have hqq : ∀ l < j, q l = q' l := by
    intro l hl; rw [hq, hq', extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl]
  have hut : ∀ (r : ℝ) (qq : ℕ → ℝ), qq = extendSeq (Fin.snoc pre r : Fin (j + 1) → ℝ) →
      0 < r → unitTime (certAlg (m := m)) b j pre past r =
        (∑ i ∈ fsT b (thr b qq j), (2 : ℝ) ^ ex b i / b i) / capT b (thr b qq j) := by
    intro r qq hqq' hr
    have hqqj : qq j = r := by rw [hqq']; exact extendSeq_snoc_last pre r
    unfold unitTime certAlg
    simp only
    rw [← hqq']
    simp_rw [certFrac_eq b qq j (by rw [hqqj]; exact hr)]
    have e : ∀ x : Fin m, (if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / capT b (thr b qq j)
        else 0) / b x = if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / b x / capT b (thr b qq j)
        else 0 := by
      intro x; split_ifs
      · rw [div_div, div_div, mul_comm]
      · simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_div]
    rfl
  rw [hut t' q' hq' ht', hut t q hq ht]
  apply avg_anti b hb
  · unfold thr
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]
      rw [certZ_congr b q q' j hqq, hqj, hq'j]
      have := Int.clog_mono_right (b := 2) ht htt'
      omega
  · exact capT_pos hm b _ (thr_le_top b q' j)

/-! ## OPT facts -/

theorem le_makespan' (C : Fin m → ℝ) (i : Fin m) : C i ≤ makespan C :=
  le_ciSup (Finite.bddAbove_range C) i

theorem makespan_le' (hm : 0 < m) (C : Fin m → ℝ) (B : ℝ) (h : ∀ i, C i ≤ B) :
    makespan C ≤ B := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ciSup_le h

theorem opt_attained (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) :
    ∃ A : Fin n → Fin m, makespan (completion s p A) = optMakespan s p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciInf_of_finite

theorem sum_eq_sum_load {n : ℕ} (p : Fin n → ℝ) (A : Fin n → Fin m) :
    ∑ j, p j = ∑ i, load p A i := by
  unfold load
  rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := p)]

theorem load_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (A : Fin n → Fin m) (hA : makespan (completion s p A) = optMakespan s p) (i : Fin m) :
    load p A i ≤ s i * optMakespan s p := by
  have h := le_makespan' (completion s p A) i
  have e : completion s p A i = load p A i / s i := rfl
  rw [e, hA, div_le_iff₀ (hs i)] at h
  linarith

theorem size_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (A : Fin n → Fin m)
    (hA : makespan (completion s p A) = optMakespan s p) (j : Fin n) :
    p j ≤ s (A j) * optMakespan s p := by
  refine le_trans ?_ (load_le_opt hm s p hs A hA (A j))
  unfold load
  exact Finset.single_le_sum (f := p) (fun l _ => (hp l).le) (by simp)

theorem opt_nonneg (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) : 0 ≤ optMakespan s p := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [← hA]
  refine le_trans ?_ (le_makespan' _ ⟨0, hm⟩)
  unfold completion load
  exact div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (hs _).le

theorem sum_le_opt_mul (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) : ∑ j, p j ≤ optMakespan s p * ∑ i, s i := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [sum_eq_sum_load p A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := load_le_opt hm s p hs A hA i
  linarith

/-- Sums over `ℕ`-indices below `n` of `extendSeq p` are sums over `Fin n`. -/
theorem sum_extendSeq {n : ℕ} (p : Fin n → ℝ) (T : Finset ℕ) (hT : T ⊆ range n) :
    ∑ l ∈ T, extendSeq p l = ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ T), p l := by
  have hmap : (univ.filter (fun l : Fin n => l.val ∈ T)).map Fin.valEmbedding = T := by
    ext l
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hl
      exact ⟨⟨l, mem_range.mp (hT hl)⟩, hl, rfl⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l _
  simp [extendSeq, l.isLt]

/-- Every schedule of makespan at most `T/2` passes the certificate test. -/
theorem certOK_of_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : j ≤ n) (T : ℝ)
    (hT : 2 * optMakespan b p ≤ T) : certOK b (extendSeq p) j T := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  set OPT := optMakespan b p with hOPT
  have hOPT0 : 0 ≤ OPT := opt_nonneg hm b p hb hp
  have hsz : ∀ l : Fin n, p l < (2 : ℝ) ^ (ex b (A l) + 1) * OPT ∨ p l ≤ 0 := by
    intro l
    have h1 := size_le_opt hm b p hb hp A hA l
    rw [← hOPT] at h1
    rcases lt_or_eq_of_le hOPT0 with h | h
    · left
      calc p l ≤ b (A l) * OPT := h1
        _ < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := mul_lt_mul_of_pos_right (b_lt b _) h
    · right; rw [← h] at h1; simpa using h1
  have hE : ∀ i, (2 : ℝ) ^ (ex b i + 1) ≤ (2 : ℝ) ^ (topEx b + 1) := fun i =>
    (zpow_le_zpow_iff' _ _).mpr (by have := ex_le_top b hb i; omega)
  have hg1 : groupSpeed b 1 = (2 : ℝ) ^ topEx b := by rw [groupSpeed_eq]; simp
  refine ⟨?_, ?_⟩
  · intro l hl
    have hln : l < n := by omega
    have e : extendSeq p l = p ⟨l, hln⟩ := by simp [extendSeq, hln]
    rw [e, hg1]
    rcases hsz ⟨l, hln⟩ with h | h
    · have : (2 : ℝ) ^ (ex b (A ⟨l, hln⟩) + 1) * OPT ≤ (2 : ℝ) ^ (topEx b + 1) * OPT :=
        mul_le_mul_of_nonneg_right (hE _) hOPT0
      have e2 : (2 : ℝ) ^ (topEx b + 1) * OPT = (2 : ℝ) ^ topEx b * (2 * OPT) := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      have : (2 : ℝ) ^ topEx b * (2 * OPT) ≤ (2 : ℝ) ^ topEx b * T :=
        mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
      linarith
    · have := hp ⟨l, hln⟩; linarith
  · intro k hk1 hkK
    set S := (range j).filter (fun l => groupSpeed b (k + 1) * T < extendSeq p l) with hS
    have hSsub : S ⊆ range n := fun l hl => by
      simp only [hS, mem_filter, mem_range] at hl; exact mem_range.mpr (by omega)
    rw [sum_extendSeq p S hSsub]
    -- every such job sits on a machine of `M_[k]` in the optimal schedule
    have hmaps : ∀ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), A l ∈ feasibleSet b k := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and, hS, mem_range] at hl
      have hlt := hl.2
      have e : extendSeq p l.val = p l := by simp [extendSeq, l.isLt]
      rw [e] at hlt
      rw [mem_feasibleSet]
      rcases hsz l with h | h
      · have hg : groupSpeed b (k + 1) * T ≥ (2 : ℝ) ^ (topEx b - k + 1) * OPT := by
          rw [groupSpeed_eq]
          have : (2 : ℝ) ^ (topEx b - k + 1) * OPT = (2 : ℝ) ^ (topEx b - k) * (2 * OPT) := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          rw [this]
          have e3 : (((k + 1 - 1 : ℕ)) : ℤ) = k := by simp
          rw [e3]
          exact mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
        have hlt2 : (2 : ℝ) ^ (topEx b - k + 1) * OPT < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := by
          linarith
        have hOPTpos : 0 < OPT := by
          by_contra hc
          have : OPT = 0 := le_antisymm (not_lt.mp hc) hOPT0
          rw [this] at hlt2; simp at hlt2
        have := (zpow_lt_zpow_iff' _ _).mp (lt_of_mul_lt_mul_right hlt2 hOPTpos.le)
        omega
      · have := hp l; linarith
    calc ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), p l
        = ∑ i ∈ feasibleSet b k, ∑ l ∈ (univ.filter (fun l : Fin n => l.val ∈ S)).filter
            (fun l => A l = i), p l :=
          (Finset.sum_fiberwise_of_maps_to hmaps p).symm
      _ ≤ ∑ i ∈ feasibleSet b k, load p A i := by
          apply Finset.sum_le_sum
          intro i _
          unfold load
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl; simp only [mem_filter] at hl ⊢; exact ⟨mem_univ _, hl.2⟩
          · intro l _ _; exact (hp l).le
      _ ≤ ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i * (2 * OPT) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 := load_le_opt hm b p hb A hA i
          have h2 : b i ≤ 2 * (2 : ℝ) ^ ex b i := by
            have := b_lt b i; rw [zpow_add_one₀ (by norm_num)] at this; linarith
          nlinarith
      _ = (2 * OPT) * levelCap b k := by
          rw [levelCap_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ T * levelCap b k := mul_le_mul_of_nonneg_right hT (levelCap_nonneg b k)

/-- `Λ_j ≤ 4·OPT`: the least passing exponent is at most `clog₂ (2 OPT)`. -/
theorem certZ_le_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    (2 : ℝ) ^ certZ b (extendSeq p) j < 4 * optMakespan b p := by
  have hn : 0 < n := by omega
  have hOPT : 0 < optMakespan b p := by
    obtain ⟨A, hA⟩ := opt_attained hm b p
    have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
    have := hp ⟨0, hn⟩
    by_contra hc
    have : optMakespan b p ≤ 0 := not_lt.mp hc
    nlinarith [hb (A ⟨0, hn⟩)]
  set z0 := Int.clog 2 (2 * optMakespan b p) with hz0
  have hz0a : 2 * optMakespan b p ≤ (2 : ℝ) ^ z0 := (le_zpow_iff (by positivity) z0).mpr le_rfl
  have hz0b : (2 : ℝ) ^ (z0 - 1) < 2 * optMakespan b p := by
    have := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) (show 0 < 2 * optMakespan b p by positivity)
    simpa using this
  have hp0 : 0 < extendSeq p 0 := extendSeq_pos p hp 0 hn
  have hle : certZ b (extendSeq p) j ≤ z0 :=
    certZ_le b _ j hj hp0 z0 (certOK_of_opt hm b hb p hp j hjn _ hz0a)
  have : (2 : ℝ) ^ certZ b (extendSeq p) j ≤ (2 : ℝ) ^ z0 := (zpow_le_zpow_iff' _ _).mpr hle
  have e : (2 : ℝ) ^ z0 = 2 * (2 : ℝ) ^ (z0 - 1) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  linarith

/-! ## Speed-size feasibility -/

theorem thr_low (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    topEx b + 1 - numGroups m ≤ thr b p j := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem two_pow_K_le (hm : 0 < m) : (2 : ℝ) ^ ((numGroups m : ℤ) - 1) ≤ m := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have e : (numGroups m : ℤ) - 1 = ((Nat.log 2 m : ℕ) : ℤ) := by unfold numGroups; push_cast; ring
  rw [e, zpow_natCast]
  exact_mod_cast h

theorem opt_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hn : 0 < n) : 0 < optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
  have := hp ⟨0, hn⟩
  by_contra hc
  have : optMakespan b p ≤ 0 := not_lt.mp hc
  nlinarith [hb (A ⟨0, hn⟩)]

theorem size_lt_top (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (j : Fin n) :
    p j < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA j
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  have h2 : b (A j) ≤ ⨆ i, b i := le_sup_b b _
  have h3 := sup_lt b
  calc p j ≤ b (A j) * optMakespan b p := h1
    _ ≤ (⨆ i, b i) * optMakespan b p := mul_le_mul_of_nonneg_right h2 hO.le
    _ < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := mul_lt_mul_of_pos_right h3 hO

theorem certX_ssf (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    SpeedSizeFeasible 8 b p (certX b p) (optMakespan b p) := by
  intro i j hx
  have hpj : 0 < extendSeq p j.val := extendSeq_pos p hp j.val j.isLt
  unfold certX at hx
  rw [certFrac_eq b _ _ hpj] at hx
  have hin : thr b (extendSeq p) j.val ≤ ex b i := by
    by_contra hc; rw [if_neg hc] at hx; exact lt_irrefl _ hx
  have hlow := thr_low b (extendSeq p) j.val
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  set E := topEx b
  set K := numGroups m
  have hbi : (2 : ℝ) ^ ex b i ≤ b i := two_ex_le b hb i
  constructor
  · have hsz : p j < (2 : ℝ) ^ (E + 1) * optMakespan b p := size_lt_top hm b hb p hp j
    by_cases hEi : E ≤ ex b i
    · have h5 : (2 : ℝ) ^ (E + 1) ≤ 2 * b i := by
        rw [zpow_add_one₀ (by norm_num)]
        have := (zpow_le_zpow_iff' _ _).mpr hEi
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hO.le
      nlinarith [hb i]
    · -- the job is not super-large: `clog p_j - z_j ≤ ex i`
      have hj0 : j.val ≠ 0 := by
        intro h0; unfold thr at hin; rw [if_pos h0] at hin; exact hEi hin
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hth : Int.clog 2 (extendSeq p j.val) - certZ b (extendSeq p) j.val ≤ ex b i := by
        unfold thr at hin; rw [if_neg hj0] at hin; push Not at hEi; omega
      have h1 : extendSeq p j.val ≤ (2 : ℝ) ^ (ex b i + certZ b (extendSeq p) j.val) :=
        (le_zpow_iff hpj _).mpr (by omega)
      have h2 := certZ_le_opt hm b hb p hp j.val hjpos j.isLt.le
      have e : extendSeq p j.val = p j := by simp [extendSeq, j.isLt]
      rw [e, zpow_add₀ (by norm_num)] at h1
      have h3 : (2 : ℝ) ^ ex b i * (2 : ℝ) ^ certZ b (extendSeq p) j.val ≤
          b i * (4 * optMakespan b p) :=
        mul_le_mul hbi h2.le (two_zpow_pos' _).le (hb i).le
      nlinarith
  · have h1 : (⨆ i', b i') < (2 : ℝ) ^ (E + 1) := sup_lt b
    have h2 : (2 : ℝ) ^ (E + 1 - K) ≤ (2 : ℝ) ^ ex b i :=
      (zpow_le_zpow_iff' _ _).mpr (le_trans hlow hin)
    have h3 := two_pow_K_le hm
    have e : (2 : ℝ) ^ (E + 1) = (2 : ℝ) ^ (E + 1 - K) * (2 : ℝ) ^ ((K : ℤ) - 1) * 2 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; congr 1; ring
    rw [div_le_iff₀ (by positivity)]
    have h4 : (2 : ℝ) ^ (E + 1) ≤ (2 : ℝ) ^ ex b i * m * 2 := by
      rw [e]
      have := two_zpow_pos' (E + 1 - K)
      have := two_zpow_pos' ((K : ℤ) - 1)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hbi hmr.le
    have h6 : 0 ≤ b i * m := by have := hb i; positivity
    have h7 : b i * (8 * m) = 8 * (b i * m) := by ring
    have h8 : (2 : ℝ) ^ ex b i * ↑m * 2 = 2 * ((2 : ℝ) ^ ex b i * ↑m) := by ring
    rw [h7]; rw [h8] at h4
    linarith

end CMProof

end

-- ===== Solutions.Work.CertB =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-- A finite set of distinct powers of two below `B` sums to less than `2B`. -/
theorem geom_bound (Z : Finset ℤ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ z ∈ Z, (2 : ℝ) ^ z < B) :
    ∑ z ∈ Z, (2 : ℝ) ^ z ≤ 2 * B := by
  rcases Z.eq_empty_or_nonempty with h | hne
  · subst h; simp; linarith
  · set zM := Z.max' hne with hzM
    have hBM : (2 : ℝ) ^ zM < B := hB zM (Z.max'_mem hne)
    set f : ℤ → ℕ := fun z => (zM - z).toNat with hf
    have hinj : Set.InjOn f Z := by
      intro x hx y hy hxy
      have hx' := Z.le_max' x hx
      have hy' := Z.le_max' y hy
      simp only [f] at hxy
      omega
    have e : ∀ z ∈ Z, (2 : ℝ) ^ z = (2 : ℝ) ^ zM * (1 / 2 : ℝ) ^ (f z) := by
      intro z hz
      have hz' := Z.le_max' z hz
      have : ((f z : ℕ) : ℤ) = zM - z := by simp only [f]; omega
      rw [one_div, inv_pow, ← zpow_natCast, this, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      congr 1; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hsum : ∑ z ∈ Z, (1 / 2 : ℝ) ^ (f z) ≤ 2 := by
      rw [← Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
      set S := Z.image f
      calc ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ ∑ k ∈ range (S.sup id + 1), (1 / 2 : ℝ) ^ k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rw [mem_range]
              have : k ≤ S.sup id := Finset.le_sup (f := id) hk
              omega
            · intro k _ _; positivity
        _ ≤ 2 := sum_geometric_two_le _
    have := two_zpow_pos' zM
    nlinarith

/-! ## The fractional makespan of `certX` -/

theorem capT_ge_top (hm : 0 < m) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) :
    (2 : ℝ) ^ topEx b ≤ capT b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  have hmem : i0 ∈ fsT b θ := by simp [fsT]; omega
  rw [capT, ← h0]
  exact Finset.single_le_sum (f := fun i => (2 : ℝ) ^ ex b i)
    (fun i _ => (two_zpow_pos' _).le) hmem

theorem frac_le_Phi (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    fracCompletion b p (certX b p) i ≤
      ∑ j, p j / capT b (thr b (extendSeq p) j.val) := by
  unfold fracCompletion
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hpj : 0 < extendSeq p j.val := extendSeq_pos p hp j.val j.isLt
  unfold certX
  rw [certFrac_eq b _ _ hpj]
  have hcap : 0 ≤ capT b (thr b (extendSeq p) j.val) :=
    Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
  split_ifs
  · have h1 : (2 : ℝ) ^ ex b i ≤ b i := two_ex_le b hb i
    have e : (2 : ℝ) ^ ex b i / capT b (thr b (extendSeq p) j.val) * p j / b i =
        p j / capT b (thr b (extendSeq p) j.val) * ((2 : ℝ) ^ ex b i / b i) := by ring
    rw [e]
    apply mul_le_of_le_one_right (div_nonneg (hp j).le hcap)
    exact div_le_one_of_le₀ h1 (hb i).le
  · simp; exact div_nonneg (hp j).le hcap

/-- `∑_i b_i ≤ 4 · S_K` (ignored machines are slower than `s̄₁/m`). -/
theorem sum_b_le (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) :
    ∑ i, b i ≤ 4 * capT b (topEx b + 1 - numGroups m) := by
  set θ := topEx b + 1 - numGroups m with hθ
  have hK := numGroups_pos m
  have hθE : θ ≤ topEx b := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun i => θ ≤ ex b i) b
  have h1 : ∑ i ∈ univ.filter (fun i => θ ≤ ex b i), b i ≤ 2 * capT b θ := by
    rw [capT, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := b_lt b i; rw [zpow_add_one₀ (by norm_num)] at this; linarith
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ θ ≤ ex b i), b i ≤ m * (2 : ℝ) ^ θ := by
    calc ∑ i ∈ univ.filter (fun i => ¬ θ ≤ ex b i), b i
        ≤ ∑ i ∈ univ.filter (fun i => ¬ θ ≤ ex b i), (2 : ℝ) ^ θ := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [mem_filter, mem_univ, true_and, not_le] at hi
          exact le_trans (b_lt b i).le ((zpow_le_zpow_iff' _ _).mpr (by omega))
      _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => (two_zpow_pos' _).le)
      _ = m * (2 : ℝ) ^ θ := by simp
  have h3 : (m : ℝ) * (2 : ℝ) ^ θ ≤ 2 * (2 : ℝ) ^ topEx b := by
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    have hmK : (m : ℝ) ≤ (2 : ℝ) ^ ((numGroups m : ℕ) : ℤ) := by
      rw [zpow_natCast]; unfold numGroups; exact_mod_cast hlt.le
    have e : (2 : ℝ) ^ ((numGroups m : ℕ) : ℤ) * (2 : ℝ) ^ θ = 2 * (2 : ℝ) ^ topEx b := by
      rw [← zpow_add₀ (by norm_num), ← zpow_one_add₀ (by norm_num)]; congr 1; omega
    have := two_zpow_pos' θ
    nlinarith
  have h4 := capT_ge_top hm b θ hθE
  linarith

theorem thr_SL (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (h : j = 0 ∨ topEx b < Int.clog 2 (p j) - certZ b p j) : thr b p j = topEx b := by
  unfold thr
  have := numGroups_pos m
  rcases h with h | h
  · simp [h]
  · by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]; omega

theorem thr_nonSL (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : j ≠ 0)
    (h : Int.clog 2 (p j) - certZ b p j ≤ topEx b)
    (hne : thr b p j ≠ topEx b + 1 - numGroups m) :
    thr b p j = Int.clog 2 (p j) - certZ b p j ∧
      topEx b + 1 - numGroups m < Int.clog 2 (p j) - certZ b p j := by
  unfold thr at hne ⊢
  simp only [hj, if_false] at hne ⊢
  omega

/-- One bucket of non-super-large jobs with the same threshold `θ` and guess `2^z`. -/
theorem bucket_bound (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (θ z : ℤ) (Bk : Finset (Fin n))
    (hBk : ∀ j ∈ Bk, j.val ≠ 0 ∧ certZ b (extendSeq p) j.val = z ∧
      Int.clog 2 (extendSeq p j.val) - z = θ ∧ θ ≤ topEx b ∧
      topEx b + 1 - numGroups m < θ) :
    ∑ j ∈ Bk, p j ≤ 2 * (2 : ℝ) ^ z * capT b θ := by
  rcases Bk.eq_empty_or_nonempty with h | hne
  · subst h; simp
    exact mul_nonneg (mul_nonneg (by norm_num) (two_zpow_pos' z).le)
      (Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le))
  set q := extendSeq p with hq
  set js := Bk.max' hne with hjs
  have hjsB := Bk.max'_mem hne
  obtain ⟨hjs0, hjsz, hjsc, hθE, hθK⟩ := hBk js hjsB
  set E := topEx b
  set K := numGroups m
  set k : ℕ := (E + 1 - θ).toNat with hk
  have hk1 : 1 ≤ k := by omega
  have hkK : k + 1 ≤ K := by omega
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr ⟨js⟩
  have hq0 : 0 < q 0 := extendSeq_pos p hp 0 hn
  have hcert := certZ_mem hm b q js.val (Nat.pos_of_ne_zero hjs0) hq0
  rw [hjsz] at hcert
  have hcond := hcert.2 k hk1 hkK
  have hfs : feasibleSet b k = fsT b θ := by
    ext i; rw [mem_feasibleSet]; simp only [fsT, mem_filter, mem_univ, true_and]
    have : ((k - 1 : ℕ) : ℤ) = E - θ := by omega
    rw [this]; constructor <;> intro h <;> omega
  have hcap : levelCap b k = capT b θ := by rw [levelCap_eq, hfs]; rfl
  have hg : groupSpeed b (k + 1) * (2 : ℝ) ^ z = (2 : ℝ) ^ (θ + z - 1) := by
    rw [groupSpeed_eq, ← zpow_add₀ (by norm_num)]; congr 1
    have : ((k + 1 - 1 : ℕ) : ℤ) = E + 1 - θ := by omega
    rw [this]; ring
  rw [hcap, hg] at hcond
  -- the jobs of the bucket other than the last are earlier jobs larger than `2^(θ+z-1)`
  set S := (range js.val).filter (fun l => (2 : ℝ) ^ (θ + z - 1) < q l) with hS
  have hSsub : S ⊆ range n := fun l hl => by
    simp only [hS, mem_filter, mem_range] at hl; exact mem_range.mpr (by omega)
  have hrest : ∑ j ∈ Bk.erase js, p j ≤ ∑ l ∈ S, q l := by
    rw [sum_extendSeq p S hSsub]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      have hjB := Finset.mem_of_mem_erase hj
      have hjne := Finset.ne_of_mem_erase hj
      have hjlt : j < js := lt_of_le_of_ne (Bk.le_max' j hjB) hjne
      obtain ⟨hj0, hjz, hjc, -, -⟩ := hBk j hjB
      simp only [mem_filter, mem_univ, true_and, hS, mem_range]
      refine ⟨hjlt, ?_⟩
      have hpj : 0 < q j.val := extendSeq_pos p hp j.val j.isLt
      have := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) hpj
      simp only [Nat.cast_ofNat] at this
      have e : Int.clog 2 (q j.val) - 1 = θ + z - 1 := by omega
      rw [e] at this; exact this
    · intro j _ _; exact (hp j).le
  have hlast : p js ≤ (2 : ℝ) ^ z * capT b θ := by
    have hpj : 0 < q js.val := extendSeq_pos p hp js.val js.isLt
    have h1 : q js.val ≤ (2 : ℝ) ^ (θ + z) := (le_zpow_iff hpj _).mpr (by omega)
    have e : q js.val = p js := by simp [hq, extendSeq, js.isLt]
    rw [e, zpow_add₀ (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ θ ≤ capT b θ :=
      le_trans ((zpow_le_zpow_iff' _ _).mpr hθE) (capT_ge_top hm b θ hθE)
    have := two_zpow_pos' z
    nlinarith
  rw [← Finset.add_sum_erase _ _ hjsB]
  have := two_zpow_pos' z
  nlinarith

/-- Fractional makespan of `certX`: at most `16 (log₂ m + 1) OPT`. -/
theorem certX_frac (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    makespan (fracCompletion b p (certX b p)) ≤
      16 * (Real.logb 2 m + 1) * optMakespan b p := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    apply makespan_le' hm
    intro i
    have : 0 ≤ optMakespan b p := by
      unfold optMakespan
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      apply le_ciInf; intro A
      refine le_trans ?_ (le_makespan' _ ⟨0, hm⟩)
      simp [completion, load]
    have hl : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
    simp [fracCompletion]
    positivity
  set q := extendSeq p with hq
  set OPT := optMakespan b p with hOPT
  have hO : 0 < OPT := opt_pos hm b hb p hp hn
  set E := topEx b with hE
  set K := numGroups m with hK
  have hK1 : 1 ≤ K := numGroups_pos m
  set θf : Fin n → ℤ := fun j => thr b q j.val with hθf
  set zf : Fin n → ℤ := fun j => certZ b q j.val with hzf
  set cf : Fin n → ℤ := fun j => Int.clog 2 (q j.val) with hcf
  have hqj : ∀ j : Fin n, q j.val = p j := fun j => by simp [hq, extendSeq, j.isLt]
  have hqpos : ∀ j : Fin n, 0 < q j.val := fun j => extendSeq_pos p hp j.val j.isLt
  -- the three groups
  set GA := univ.filter (fun j : Fin n => θf j = E + 1 - K) with hGA
  set R := univ.filter (fun j : Fin n => ¬ θf j = E + 1 - K) with hR
  set SL : Fin n → Prop := fun j => j.val = 0 ∨ E < cf j - zf j with hSL
  set GS := R.filter SL with hGS
  set GB := R.filter (fun j => ¬ SL j) with hGB
  set Φ := ∑ j, p j / capT b (θf j) with hΦ
  have hsplit1 := Finset.sum_filter_add_sum_filter_not univ (fun j : Fin n => θf j = E + 1 - K)
    (fun j => p j / capT b (θf j))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not R SL (fun j => p j / capT b (θf j))
  -- group A: the last level
  have hA : ∑ j ∈ GA, p j / capT b (θf j) ≤ 4 * OPT := by
    have hcpos : 0 < capT b (E + 1 - K) := capT_pos hm b _ (by omega)
    calc ∑ j ∈ GA, p j / capT b (θf j) = ∑ j ∈ GA, p j / capT b (E + 1 - K) := by
          apply Finset.sum_congr rfl; intro j hj
          simp only [hGA, mem_filter, mem_univ, true_and] at hj; rw [hj]
      _ ≤ ∑ j, p j / capT b (E + 1 - K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => div_nonneg (hp j).le hcpos.le)
      _ = (∑ j, p j) / capT b (E + 1 - K) := by rw [Finset.sum_div]
      _ ≤ 4 * OPT := by
          rw [div_le_iff₀ hcpos]
          have h1 := sum_le_opt_mul hm b p hb
          have h2 := sum_b_le hm b hb
          calc ∑ j, p j ≤ OPT * ∑ i, b i := h1
            _ ≤ OPT * (4 * capT b (E + 1 - K)) := mul_le_mul_of_nonneg_left h2 hO.le
            _ = 4 * OPT * capT b (E + 1 - K) := by ring
  -- group S: the super-large jobs
  have hS : ∑ j ∈ GS, p j / capT b (θf j) ≤ 10 * OPT := by
    have hcE : (2 : ℝ) ^ E ≤ capT b E := capT_ge_top hm b E le_rfl
    have hEpos := two_zpow_pos' E
    have hθS : ∀ j ∈ GS, θf j = E := by
      intro j hj
      simp only [hGS, mem_filter] at hj
      exact thr_SL b q j.val hj.2
    have hle1 : ∑ j ∈ GS, p j / capT b (θf j) ≤ ∑ j ∈ GS, p j / (2 : ℝ) ^ E := by
      apply Finset.sum_le_sum; intro j hj
      rw [hθS j hj]
      exact div_le_div_of_nonneg_left (hp j).le hEpos hcE
    have hsz : ∀ j : Fin n, p j < (2 : ℝ) ^ (E + 1) * OPT := fun j => size_lt_top hm b hb p hp j
    have hsplit3 := Finset.sum_filter_add_sum_filter_not GS (fun j : Fin n => j.val = 0)
      (fun j => p j / (2 : ℝ) ^ E)
    -- the first job
    have h0 : ∑ j ∈ GS.filter (fun j : Fin n => j.val = 0), p j / (2 : ℝ) ^ E ≤ 2 * OPT := by
      calc ∑ j ∈ GS.filter (fun j : Fin n => j.val = 0), p j / (2 : ℝ) ^ E
          ≤ ∑ j ∈ ({⟨0, hn⟩} : Finset (Fin n)), p j / (2 : ℝ) ^ E := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [mem_filter] at hj
              simp only [Finset.mem_singleton]; ext; exact hj.2
            · intro j _ _; exact div_nonneg (hp j).le hEpos.le
        _ = p ⟨0, hn⟩ / (2 : ℝ) ^ E := by simp
        _ ≤ 2 * OPT := by
            rw [div_le_iff₀ hEpos]
            have := hsz ⟨0, hn⟩
            rw [zpow_add_one₀ (by norm_num)] at this
            linarith
    -- the later super-large jobs: distinct exponents `ζ_j = clog p_j - E`
    set GS' := GS.filter (fun j : Fin n => ¬ j.val = 0) with hGS'
    have hmemS : ∀ j ∈ GS', j.val ≠ 0 ∧ E < cf j - zf j := by
      intro j hj
      simp only [hGS', hGS, mem_filter] at hj
      refine ⟨hj.2, ?_⟩
      rcases hj.1.2 with h | h
      · exact absurd h hj.2
      · exact h
    set ζ : Fin n → ℤ := fun j => cf j - E with hζ
    have hstrict : ∀ j ∈ GS', ∀ j' ∈ GS', j < j' → ζ j < ζ j' := by
      intro j hj j' hj' hlt
      obtain ⟨hj0, hjS⟩ := hmemS j hj
      obtain ⟨hj'0, hj'S⟩ := hmemS j' hj'
      have hq0 : 0 < q 0 := extendSeq_pos p hp 0 hn
      have hcert := certZ_mem hm b q j'.val (Nat.pos_of_ne_zero hj'0) hq0
      have h1 := hcert.1 j.val hlt
      have hg : groupSpeed b 1 * (2 : ℝ) ^ certZ b q j'.val = (2 : ℝ) ^ (E + zf j') := by
        rw [groupSpeed_eq, ← zpow_add₀ (by norm_num)]; simp [hzf, hE]
      rw [hg, le_zpow_iff (hqpos j)] at h1
      simp only [hζ, hcf, hzf] at h1 hj'S ⊢
      omega
    have hinj : Set.InjOn ζ GS' := by
      intro j hj j' hj' he
      rcases lt_trichotomy j j' with h | h | h
      · exact absurd he (ne_of_lt (hstrict j hj j' hj' h))
      · exact h
      · exact absurd he.symm (ne_of_lt (hstrict j' hj' j hj h))
    have hζB : ∀ z ∈ GS'.image ζ, (2 : ℝ) ^ z < 4 * OPT := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have h1 := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) (hqpos j)
      simp only [Nat.cast_ofNat] at h1
      rw [hqj j] at h1
      have h2 := hsz j
      have e : (2 : ℝ) ^ ζ j * (2 : ℝ) ^ (E + 1) = 4 * (2 : ℝ) ^ (Int.clog 2 (q j.val) - 1) := by
        rw [← zpow_add₀ (by norm_num)]
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [this, ← zpow_add₀ (by norm_num)]; congr 1; simp only [hζ, hcf]; ring
      have hEp := two_zpow_pos' (E + 1)
      rw [hqj j] at e
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hEp.le]
    have hrest : ∑ j ∈ GS', p j / (2 : ℝ) ^ E ≤ 8 * OPT := by
      calc ∑ j ∈ GS', p j / (2 : ℝ) ^ E ≤ ∑ j ∈ GS', (2 : ℝ) ^ ζ j := by
            apply Finset.sum_le_sum; intro j _
            rw [div_le_iff₀ hEpos, ← zpow_add₀ (by norm_num)]
            have : ζ j + E = Int.clog 2 (q j.val) := by simp only [hζ, hcf]; ring
            rw [this, ← hqj j]
            exact (le_zpow_iff (hqpos j) _).mpr le_rfl
        _ = ∑ z ∈ GS'.image ζ, (2 : ℝ) ^ z := (Finset.sum_image hinj).symm
        _ ≤ 2 * (4 * OPT) := geom_bound _ _ (by positivity) hζB
        _ = 8 * OPT := by ring
    linarith
  -- group B: the bucketed levels
  have hB : ∑ j ∈ GB, p j / capT b (θf j) ≤ 16 * (K - 1 : ℝ) * OPT := by
    have hmemB : ∀ j ∈ GB, j.val ≠ 0 ∧ θf j = cf j - zf j ∧ E + 1 - K < θf j ∧ θf j ≤ E := by
      intro j hj
      simp only [hGB, hR, mem_filter, mem_univ, true_and, hSL, not_or, not_lt] at hj
      obtain ⟨hne, hj0, hle⟩ := hj
      have := thr_nonSL b q j.val hj0 hle hne
      refine ⟨hj0, this.1, ?_, ?_⟩
      · show E + 1 - K < thr b q j.val
        rw [this.1]; exact this.2
      · exact thr_le_top b q j.val
    -- group by threshold
    have hmaps : ∀ j ∈ GB, θf j ∈ Finset.Ioc (E + 1 - K) E := by
      intro j hj
      obtain ⟨-, -, h1, h2⟩ := hmemB j hj
      exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hper : ∀ θ ∈ Finset.Ioc (E + 1 - K) E,
        ∑ j ∈ GB.filter (fun j => θf j = θ), p j / capT b (θf j) ≤ 16 * OPT := by
      intro θ hθ
      have hθ' := Finset.mem_Ioc.mp hθ
      have hcpos : 0 < capT b θ := capT_pos hm b θ hθ'.2
      set Gθ := GB.filter (fun j => θf j = θ)
      calc ∑ j ∈ Gθ, p j / capT b (θf j) = (∑ j ∈ Gθ, p j) / capT b θ := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j hj
            simp only [Gθ, mem_filter] at hj; rw [hj.2]
        _ ≤ 16 * OPT := by
            rw [div_le_iff₀ hcpos]
            have hmapsz : ∀ j ∈ Gθ, zf j ∈ Gθ.image zf := fun j hj => Finset.mem_image_of_mem _ hj
            rw [← Finset.sum_fiberwise_of_maps_to hmapsz]
            calc ∑ z ∈ Gθ.image zf, ∑ j ∈ Gθ.filter (fun j => zf j = z), p j
                ≤ ∑ z ∈ Gθ.image zf, 2 * (2 : ℝ) ^ z * capT b θ := by
                  apply Finset.sum_le_sum
                  intro z _
                  apply bucket_bound hm b hb p hp θ z
                  intro j hj
                  simp only [Gθ, mem_filter] at hj
                  obtain ⟨⟨hjB, hjθ⟩, hjz⟩ := hj
                  obtain ⟨hj0, hθc, h1, h2⟩ := hmemB j hjB
                  refine ⟨hj0, hjz, ?_, hjθ ▸ h2, hjθ ▸ h1⟩
                  simp only [hθf, hcf, hzf, hq] at hθc hjθ hjz ⊢; omega
              _ = 2 * capT b θ * ∑ z ∈ Gθ.image zf, (2 : ℝ) ^ z := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
              _ ≤ 2 * capT b θ * (2 * (4 * OPT)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply geom_bound _ _ (by positivity)
                  intro z hz
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                  simp only [Gθ, mem_filter] at hj
                  obtain ⟨hj0, -⟩ := hmemB j hj.1
                  exact certZ_le_opt hm b hb p hp j.val (Nat.pos_of_ne_zero hj0) j.isLt.le
              _ = 16 * OPT * capT b θ := by ring
    calc ∑ θ ∈ Finset.Ioc (E + 1 - K) E, ∑ j ∈ GB.filter (fun j => θf j = θ),
          p j / capT b (θf j)
        ≤ ∑ θ ∈ Finset.Ioc (E + 1 - K) E, 16 * OPT := Finset.sum_le_sum hper
      _ = 16 * (K - 1 : ℝ) * OPT := by
          rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
          have : ((E - (E + 1 - K)).toNat : ℝ) = (K : ℝ) - 1 := by
            have : (E - (E + 1 - K)).toNat = K - 1 := by omega
            rw [this]; push_cast [hK1]; ring
          rw [this]; ring
  -- total
  have hΦ : Φ ≤ 16 * (Real.logb 2 m + 1) * OPT := by
    have hKlog : ((K : ℝ) - 1) ≤ Real.logb 2 m := by
      have : (K : ℝ) - 1 = (Nat.log 2 m : ℝ) := by
        simp only [hK, numGroups]; push_cast; ring
      rw [this]
      have h := Nat.pow_log_le_self 2 hm.ne'
      have h2 : ((2 : ℝ) ^ (Nat.log 2 m)) ≤ m := by exact_mod_cast h
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm)]
      simpa using h2
    have : Φ = ∑ j ∈ GA, p j / capT b (θf j) + (∑ j ∈ GS, p j / capT b (θf j) +
        ∑ j ∈ GB, p j / capT b (θf j)) := by
      rw [hΦ, ← hsplit1, hsplit2]
    rw [this]
    nlinarith
  apply makespan_le' hm
  intro i
  exact le_trans (frac_le_Phi b hb p hp i) hΦ

end CMProof

end

-- ===== Solutions.Work.CertC =====
section
open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## Machine side: Archer–Tardos payments -/

theorem atPay_truthful {m : ℕ} (A : OnlineAlg m) (hmono : MachineMonotone A) :
    MachineTruthful A (atPay A) := by
  intro n p hp b hb i σ' hσ'
  set L := atLoad A b p i with hL
  have hanti : AntitoneOn L (Set.Ioi 0) := by
    intro u hu u' hu' huu'
    simp only [Set.mem_Ioi] at hu hu'
    have := hmono n p hp b hb i (1 / u') (1 / u) (by positivity)
      (one_div_le_one_div_of_le hu huu')
    simpa [L, atLoad] using this
  have hint : ∀ a c : ℝ, 0 < a → 0 < c → IntervalIntegrable L MeasureTheory.volume a c := by
    intro a c ha hc
    apply AntitoneOn.intervalIntegrable
    apply hanti.mono
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact lt_of_lt_of_le ha h.1
    · exact lt_of_lt_of_le hc h.1
  have hLb' : atLoad A (Function.update b i σ') p i = L := by
    funext u; simp [L, atLoad]
  set c := 1 / b i with hc
  set c' := 1 / σ' with hc'
  have hcpos : 0 < c := by have := hb i; positivity
  have hc'pos : 0 < c' := by positivity
  have hloadb : expLoad A b p i = L c := by
    simp only [L, atLoad, c]
    congr 1
    rw [one_div_one_div]; simp
  have hloadb' : expLoad A (Function.update b i σ') p i = L c' := by
    simp only [L, atLoad, c']
    congr 1
    rw [one_div_one_div]
  have hpay_b : atPay A b n p i = c * L c - ∫ u in (1 : ℝ)..c, L u := rfl
  have hpay_b' : atPay A (Function.update b i σ') n p i
      = c' * L c' - ∫ u in (1 : ℝ)..c', L u := by
    unfold atPay; rw [hLb']; simp [c']
  unfold machineUtility
  rw [hpay_b, hpay_b', hloadb, hloadb']
  have hsplit : (∫ u in (1 : ℝ)..c', L u) - ∫ u in (1 : ℝ)..c, L u = ∫ u in c..c', L u :=
    intervalIntegral.integral_interval_sub_left (hint 1 c' one_pos hc'pos)
      (hint 1 c one_pos hcpos)
  have hdiv : ∀ x : ℝ, x / b i = c * x := by intro x; simp [c]; ring
  rw [hdiv, hdiv]
  suffices h : (c' - c) * L c' ≤ ∫ u in c..c', L u by
    nlinarith [hsplit, h]
  rcases le_total c c' with hcc | hcc
  · have : ∫ u in c..c', L c' ≤ ∫ u in c..c', L u := by
      apply intervalIntegral.integral_mono_on hcc intervalIntegrable_const (hint c c' hcpos hc'pos)
      intro x hx
      exact hanti (lt_of_lt_of_le hcpos hx.1) hc'pos hx.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  · have : ∫ u in c'..c, L u ≤ ∫ u in c'..c, L c' := by
      apply intervalIntegral.integral_mono_on hcc (hint c' c hc'pos hcpos) intervalIntegrable_const
      intro x hx
      exact hanti hc'pos (lt_of_lt_of_le hc'pos hx.1) hx.1
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-! ## Job side: Myerson fees via Lemma 18 -/

theorem myersonFee_truthful {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) (hmono : JobMonotone A) :
    JobTruthful A (myersonFee A) := by
  rw [lemma_18 A hA]
  refine ⟨hmono, ?_⟩
  intro b hb j pre hpre past
  refine ⟨-∑ i, curCompletion b pre past i * A.alloc b j (Fin.snoc pre 0) past i, ?_⟩
  intro p hp
  unfold myersonFee
  simp only [Fin.init_snoc, Fin.snoc_last]
  unfold unitTime
  rw [Finset.mul_sum]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have : ∀ i, 1 / b i * (p * A.alloc b j (Fin.snoc pre p) past i) =
      p * (A.alloc b j (Fin.snoc pre p) past i / b i) := by intro i; ring
  simp only [this]
  ring

/-! ## The competitive bounds -/

theorem roundProb_nonneg' {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (ω : Fin n → Fin m) : 0 ≤ roundProb x ω :=
  Finset.prod_nonneg (fun j _ => hx _ _)

theorem roundProb_sum {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ j, ∑ i, x i j = 1) :
    ∑ ω, roundProb x ω = 1 := by
  unfold roundProb
  rw [sum_prod_fact (fun j i => x i j)]
  simp [hx]

theorem makespan_nonneg' (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (ω : Fin n → Fin m) :
    0 ≤ makespan (completion s p ω) := by
  have h0 : 0 ≤ completion s p ω ⟨0, hm⟩ := by
    unfold completion load
    apply div_nonneg _ (hs _).le
    exact Finset.sum_nonneg (fun j _ => (hp j).le)
  exact h0.trans (le_makespan' _ _)

theorem certX_frac_alloc (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) : IsFracAlloc (certX b p) :=
  ⟨fun i j => certFrac_nonneg b _ j.val (extendSeq_pos p hp j.val j.isLt) i,
   fun j => certFrac_sum hm b _ j.val (extendSeq_pos p hp j.val j.isLt)⟩

theorem logb_add_one_pos (hm : 0 < m) : 1 ≤ Real.logb 2 m + 1 := by
  have : 0 ≤ Real.logb 2 m := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hm
  linarith

theorem cert_competitive :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        expObj (certAlg (m := m)) s p (fun ω => makespan (completion s p ω)) ≤
            C * (Real.logb 2 m + 1) * optMakespan s p ∧
          1 - 1 / (m : ℝ) ^ 2 ≤
            probEvent (certAlg (m := m)) s p (fun ω => makespan (completion s p ω) ≤
              C * (Real.logb 2 m + 1) * optMakespan s p) := by
  obtain ⟨C8, C8', hC8, hC8', h8⟩ := lemma_8 8 (by norm_num)
  refine ⟨16 * C8 + C8', by positivity, ?_⟩
  intro m hm n s p hs hp
  set x := certX s p with hx
  set OPT := optMakespan s p with hOPT
  set ℓ := Real.logb 2 m + 1 with hℓ
  have hℓ1 : 1 ≤ ℓ := logb_add_one_pos hm
  have hOPT0 : 0 ≤ OPT := opt_nonneg hm s p hs hp
  have hfa := certX_frac_alloc hm s p hp
  have hfrac : makespan (fracCompletion s p x) ≤ (16 * ℓ) * OPT := by
    have := certX_frac hm s hs p hp
    simpa [hx, hOPT, hℓ, mul_assoc] using this
  obtain ⟨hgood, hworst⟩ := h8 m n hm s p x (16 * ℓ) hs hp hfa (certX_ssf hm s hs p hp) hfrac
  have hmax : max ℓ (16 * ℓ) = 16 * ℓ := max_eq_right (by linarith)
  rw [hmax] at hgood
  -- outcome probabilities
  have hprob : ∀ ω, outcomeProb (certAlg (m := m)) s p ω = roundProb x ω :=
    fun ω => outcomeProb_cert s p ω
  have hP0 : ∀ ω, 0 ≤ roundProb x ω := roundProb_nonneg' x hfa.1
  have hP1 : ∑ ω, roundProb x ω = 1 := roundProb_sum x hfa.2
  have hB : C8 * (16 * ℓ) * OPT ≤ (16 * C8 + C8') * ℓ * OPT := by
    have : C8 * (16 * ℓ) ≤ (16 * C8 + C8') * ℓ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hOPT0
  classical
  constructor
  · -- expectation
    unfold expObj
    simp_rw [hprob]
    set M := fun ω : Fin n → Fin m => makespan (completion s p ω) with hM
    set G := fun ω : Fin n → Fin m => M ω ≤ C8 * (16 * ℓ) * OPT with hG
    have hsplit := (Finset.sum_filter_add_sum_filter_not univ G (fun ω => roundProb x ω * M ω)).symm
    rw [hsplit]
    have h1 : ∑ ω ∈ univ.filter G, roundProb x ω * M ω ≤ C8 * (16 * ℓ) * OPT := by
      calc ∑ ω ∈ univ.filter G, roundProb x ω * M ω
          ≤ ∑ ω ∈ univ.filter G, roundProb x ω * (C8 * (16 * ℓ) * OPT) := by
            apply Finset.sum_le_sum; intro ω hω
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hP0 ω)
        _ = (∑ ω ∈ univ.filter G, roundProb x ω) * (C8 * (16 * ℓ) * OPT) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * (C8 * (16 * ℓ) * OPT) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [← hP1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun ω _ _ => hP0 ω)
        _ = C8 * (16 * ℓ) * OPT := one_mul _
    have hbadP : ∑ ω ∈ univ.filter (fun ω => ¬ G ω), roundProb x ω ≤ 1 / (m : ℝ) ^ 2 := by
      have hs' := Finset.sum_filter_add_sum_filter_not univ G (fun ω => roundProb x ω)
      rw [hP1] at hs'
      unfold roundProbEvent at hgood
      linarith
    have h2 : ∑ ω ∈ univ.filter (fun ω => ¬ G ω), roundProb x ω * M ω ≤ C8' * OPT := by
      calc ∑ ω ∈ univ.filter (fun ω => ¬ G ω), roundProb x ω * M ω
          ≤ ∑ ω ∈ univ.filter (fun ω => ¬ G ω), roundProb x ω * (C8' * (m : ℝ) ^ 2 * OPT) := by
            apply Finset.sum_le_sum; intro ω _
            rcases (hP0 ω).lt_or_eq with hpos | hzero
            · exact mul_le_mul_of_nonneg_left (hworst ω hpos) (hP0 ω)
            · rw [← hzero]; simp
        _ = (∑ ω ∈ univ.filter (fun ω => ¬ G ω), roundProb x ω) * (C8' * (m : ℝ) ^ 2 * OPT) := by
            rw [Finset.sum_mul]
        _ ≤ 1 / (m : ℝ) ^ 2 * (C8' * (m : ℝ) ^ 2 * OPT) :=
            mul_le_mul_of_nonneg_right hbadP (by positivity)
        _ = C8' * OPT := by
            have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp
    have h3 : C8' * OPT ≤ C8' * ℓ * OPT := by
      have : C8' ≤ C8' * ℓ := by nlinarith
      exact mul_le_mul_of_nonneg_right this hOPT0
    nlinarith [h1, h2, h3, hB]
  · -- probability
    unfold probEvent
    simp_rw [hprob]
    refine le_trans hgood ?_
    unfold roundProbEvent
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω.trans hB
    · intro ω _ _; exact hP0 ω

/-- All properties of `certMech` except polynomial time. -/
theorem certMech_props :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (certMech m).alg ∧ MachineTruthful (certMech m).alg (certMech m).pay ∧
        JobTruthful (certMech m).alg (certMech m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (certMech m).alg s p (fun ω => makespan (completion s p ω)) ≤
              C * (Real.logb 2 m + 1) * optMakespan s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (certMech m).alg s p (fun ω => makespan (completion s p ω) ≤
                C * (Real.logb 2 m + 1) * optMakespan s p) := by
  obtain ⟨C, hC, h⟩ := cert_competitive
  refine ⟨C, hC, fun m hm => ⟨certAlg_valid hm, atPay_truthful _ (certAlg_machineMonotone hm),
    myersonFee_truthful _ (certAlg_valid hm) (certAlg_jobMonotone hm), h m hm⟩⟩

end CMProof

end

-- ===== Solutions.Work.LqA =====
section
/-!
# The `ℓq` mechanism `lqMech`: shares, the certificate test, monotonicity
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Weights -/

/-- The weight `s̄_i^γ`. -/
noncomputable def wt (γ : ℝ) (b : Fin m → ℝ) (i : Fin m) : ℝ := ((2 : ℝ) ^ ex b i) ^ γ

theorem wt_pos (γ : ℝ) (b : Fin m → ℝ) (i : Fin m) : 0 < wt γ b i :=
  Real.rpow_pos_of_pos (two_zpow_pos' _) γ

theorem zr_mono {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℤ} (h : x ≤ y) :
    ((2 : ℝ) ^ x) ^ γ ≤ ((2 : ℝ) ^ y) ^ γ :=
  Real.rpow_le_rpow (two_zpow_pos' _).le ((zpow_le_zpow_iff' _ _).mpr h) hγ

theorem zr_add (γ : ℝ) (x a : ℤ) :
    ((2 : ℝ) ^ (x + a)) ^ γ = ((2 : ℝ) ^ a) ^ γ * ((2 : ℝ) ^ x) ^ γ := by
  rw [zpow_add₀ (by norm_num), Real.mul_rpow (two_zpow_pos' _).le (two_zpow_pos' _).le]; ring

theorem lqCap_eq (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) :
    lqCap γ b k = ∑ i ∈ feasibleSet b k, wt γ b i := rfl

theorem lqCap_nonneg (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) : 0 ≤ lqCap γ b k :=
  Finset.sum_nonneg (fun i _ => (wt_pos γ b i).le)

theorem top_le_lqCap (hm : 0 < m) (γ : ℝ) (b : Fin m → ℝ) (k : ℕ) :
    ((2 : ℝ) ^ topEx b) ^ γ ≤ lqCap γ b k := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  have hmem : i0 ∈ feasibleSet b k := by
    rw [mem_feasibleSet, h0]; omega
  rw [lqCap_eq, ← h0]
  exact Finset.single_le_sum (f := fun i => wt γ b i) (fun i _ => (wt_pos γ b i).le) hmem

/-! ## The certificate test -/

theorem lqOK_mono_T {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hp : ∀ l < j, 0 ≤ p l) {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') (h : lqOK γ b p j T) :
    lqOK γ b p j T' := by
  obtain ⟨h0, hk⟩ := h
  refine ⟨fun l hl => le_trans (h0 l hl)
      (mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b 1).le), ?_⟩
  intro k hk1 hkK
  have hsub : (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l) ⊆
      (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) := by
    intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    refine ⟨hl.1, lt_of_le_of_lt ?_ hl.2⟩
    exact mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b _).le
  have hs0 : 0 ≤ ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l :=
    Finset.sum_nonneg (fun l hl => hp l (mem_range.mp (mem_filter.mp hl).1))
  have hsle : ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l ≤
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro l hl _
    simp only [mem_filter, mem_range] at hl
    exact hp l hl.1
  calc (∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l) ^ γ
      ≤ (∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l) ^ γ :=
        Real.rpow_le_rpow hs0 hsle hγ.le
    _ ≤ T ^ γ * lqCap γ b k := hk k hk1 hkK
    _ ≤ T' ^ γ * lqCap γ b k :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT hTT hγ.le) (lqCap_nonneg γ b k)

/-- Domination: raising rounded speeds keeps the test passing. -/
theorem lqOK_dom (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (h : lqOK γ b p j T) : lqOK γ b' p j T := by
  obtain ⟨h0, hk⟩ := h
  have hE : topEx b ≤ topEx b' := by
    obtain ⟨i0, h0'⟩ := exists_ex_top hm b
    rw [← h0']; exact le_trans (hex i0) (ex_le_top b' hb' i0)
  have hg1 : groupSpeed b 1 ≤ groupSpeed b' 1 := by
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (h0 l hl) (mul_le_mul_of_nonneg_right hg1 hT), ?_⟩
  intro k hk1 hkK
  set d := topEx b' - topEx b with hd
  by_cases hkd : (k : ℤ) ≤ d
  · have hempty : (range j).filter (fun l => groupSpeed b' (k + 1) * T < p l) = ∅ := by
      ext l
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hl
      refine le_trans (h0 l hl) (mul_le_mul_of_nonneg_right ?_ hT)
      rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']
      push_cast; omega
    rw [hempty, Finset.sum_empty, Real.zero_rpow hγ.ne']
    exact mul_nonneg (Real.rpow_nonneg hT γ) (lqCap_nonneg γ b' k)
  · push Not at hkd
    set k' := k - d.toNat with hk'
    have hk'1 : 1 ≤ k' := by omega
    have hg : groupSpeed b' (k + 1) = groupSpeed b (k' + 1) := by
      rw [groupSpeed_eq, groupSpeed_eq]; congr 1; push_cast; omega
    have hcap : lqCap γ b k' ≤ lqCap γ b' k := by
      rw [lqCap_eq, lqCap_eq]
      calc ∑ i ∈ feasibleSet b k', wt γ b i
          ≤ ∑ i ∈ feasibleSet b k', wt γ b' i :=
            Finset.sum_le_sum (fun i _ => zr_mono hγ.le (hex i))
        _ ≤ ∑ i ∈ feasibleSet b' k, wt γ b' i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_feasibleSet] at hi ⊢
              have := hex i
              omega
            · intro i _ _; exact (wt_pos γ b' i).le
    rw [hg]
    calc (∑ l ∈ (range j).filter (fun l => groupSpeed b (k' + 1) * T < p l), p l) ^ γ
        ≤ T ^ γ * lqCap γ b k' := hk k' hk'1 (by omega)
      _ ≤ T ^ γ * lqCap γ b' k := mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hT γ)

/-- Shifting every exponent by `a` rescales the test by `2^a`. -/
theorem lqOK_shift (hm : 0 < m) (γ : ℝ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) (hT : 0 ≤ T) : lqOK γ b' p j T ↔ lqOK γ b p j ((2 : ℝ) ^ a * T) := by
  have hE : topEx b' = topEx b + a := by
    apply le_antisymm
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b'
      rw [← h0, hex i0]; have := ex_le_top b hb i0; omega
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b
      rw [← h0]; have := ex_le_top b' hb' i0; rw [hex i0] at this; omega
  have hg : ∀ k, groupSpeed b' k * T = groupSpeed b k * ((2 : ℝ) ^ a * T) := by
    intro k
    rw [groupSpeed_eq, groupSpeed_eq, ← mul_assoc, ← zpow_add₀ (by norm_num), hE]
    congr 2; ring
  have hfs : ∀ k, feasibleSet b' k = feasibleSet b k := by
    intro k; ext i
    rw [mem_feasibleSet, mem_feasibleSet, hE, hex i]; omega
  have hcap : ∀ k, T ^ γ * lqCap γ b' k = ((2 : ℝ) ^ a * T) ^ γ * lqCap γ b k := by
    intro k
    rw [lqCap_eq, lqCap_eq, hfs, Finset.mul_sum, Finset.mul_sum,
      Real.mul_rpow (two_zpow_pos' _).le hT]
    apply Finset.sum_congr rfl; intro i _
    unfold wt
    rw [hex i, zr_add]; ring
  unfold lqOK
  simp only [hg, hcap]

theorem lqOK_large (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (hbig : ∀ l < j, p l ≤ groupSpeed b (numGroups m) * T) :
    lqOK γ b p j T := by
  have hgK : ∀ k, 1 ≤ k → k ≤ numGroups m → groupSpeed b (numGroups m) ≤ groupSpeed b k := by
    intro k hk hkK
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (hbig l hl) (mul_le_mul_of_nonneg_right
    (hgK 1 le_rfl (by unfold numGroups; omega)) hT), ?_⟩
  intro k hk1 hkK
  have hempty : (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) = ∅ := by
    ext l
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hl
    exact le_trans (hbig l hl) (mul_le_mul_of_nonneg_right (hgK (k + 1) (by omega) hkK) hT)
  rw [hempty, Finset.sum_empty, Real.zero_rpow hγ.ne']
  exact mul_nonneg (Real.rpow_nonneg hT γ) (lqCap_nonneg γ b k)

/-- The set of passing exponents. -/
def zsetQ (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : Set ℤ :=
  {z : ℤ | lqOK γ b p j ((2 : ℝ) ^ z)}

theorem zsetQ_nonempty (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ)
    (j : ℕ) : (zsetQ γ b p j).Nonempty := by
  set M := ∑ l ∈ range j, |p l| with hM
  have hg := groupSpeed_pos b (numGroups m)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpos : 0 < (M + 1) / groupSpeed b (numGroups m) := div_pos (by linarith) hg
  set z := Int.clog 2 ((M + 1) / groupSpeed b (numGroups m)) with hz
  have hz' := (le_zpow_iff hpos z).mpr le_rfl
  refine ⟨z, lqOK_large hm hγ b p j _ (two_zpow_pos' z).le ?_⟩
  intro l hl
  have h1 : p l ≤ M := by
    calc p l ≤ |p l| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun l => |p l|) (fun l _ => abs_nonneg _)
          (mem_range.mpr hl)
  rw [div_le_iff₀ hg] at hz'
  linarith

theorem zsetQ_bddBelow (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp0 : 0 < p 0) : BddBelow (zsetQ γ b p j) := by
  refine ⟨Int.clog 2 (p 0 / groupSpeed b 1), ?_⟩
  intro z hz
  have h := hz.1 0 hj
  have hg := groupSpeed_pos b 1
  rw [← le_zpow_iff (div_pos hp0 hg), div_le_iff₀ hg]
  linarith

theorem lqZ_mem (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp0 : 0 < p 0) : lqOK γ b p j ((2 : ℝ) ^ lqZ γ b p j) :=
  Int.csInf_mem (zsetQ_nonempty hm hγ b p j) (zsetQ_bddBelow γ b p j hj hp0)

theorem lqZ_le (γ : ℝ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0)
    (z : ℤ) (hz : lqOK γ b p j ((2 : ℝ) ^ z)) : lqZ γ b p j ≤ z :=
  csInf_le (zsetQ_bddBelow γ b p j hj hp0) hz

theorem lqOK_iff_le (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) (z : ℤ) :
    lqOK γ b p j ((2 : ℝ) ^ z) ↔ lqZ γ b p j ≤ z := by
  have hp0 : 0 < p 0 := hp 0 hj
  constructor
  · exact lqZ_le γ b p j hj hp0 z
  · intro h
    exact lqOK_mono_T hγ b p j (fun l hl => (hp l hl).le) (two_zpow_pos' _).le
      ((zpow_le_zpow_iff' _ _).mpr h) (lqZ_mem hm hγ b p j hj hp0)

theorem lqZ_dom (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) : lqZ γ b' p j ≤ lqZ γ b p j := by
  apply lqZ_le γ b' p j hj (hp 0 hj)
  exact lqOK_dom hm hγ b b' hb hb' hex p j (two_zpow_pos' _).le
    (lqZ_mem hm hγ b p j hj (hp 0 hj))

theorem lqZ_shift (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) : lqZ γ b' p j = lqZ γ b p j - a := by
  have key : ∀ z : ℤ, lqOK γ b' p j ((2 : ℝ) ^ z) ↔ lqOK γ b p j ((2 : ℝ) ^ (z + a)) := by
    intro z
    rw [lqOK_shift hm γ b b' hb hb' a hex p j _ (two_zpow_pos' _).le, ← zpow_add₀ (by norm_num),
      add_comm a z]
  apply le_antisymm
  · rw [← lqOK_iff_le hm hγ b' p j hj hp, key, sub_add_cancel]
    exact lqZ_mem hm hγ b p j hj (hp 0 hj)
  · have h := lqZ_mem hm hγ b' p j hj (hp 0 hj)
    rw [key, lqOK_iff_le hm hγ b p j hj hp] at h
    omega

/-! ## Thresholds and shares -/

/-- The exponent threshold of job `j`. -/
noncomputable def thrQ (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 ∨ top = true then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - lqZ γ b p j))

theorem thrQ_le_top (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    thrQ γ top b p j ≤ topEx b := by
  unfold thrQ; have := numGroups_pos m; split_ifs <;> omega

theorem mem_fs_lq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j)
    (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b (if top then 0 else lqLam γ b p j) (p j)) ↔
      thrQ γ top b p j ≤ ex b i := by
  unfold thrQ
  by_cases ht : top = true
  · simp only [ht, if_true, or_true]
    rw [jobLevel_zero b _ hpj, mem_fs_one]
  · have ht' : top = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, if_false, or_false]
    unfold lqLam
    by_cases hj : j = 0
    · simp only [hj, if_true]
      rw [jobLevel_zero b _ (hj ▸ hpj), mem_fs_one]
    · simp only [hj, if_false]
      exact mem_fs_level b _ _ hpj i

theorem fs_lq_eq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    feasibleSet b (jobLevel b (if top then 0 else lqLam γ b p j) (p j)) =
      fsT b (thrQ γ top b p j) := by
  ext i; rw [mem_fs_lq γ top b p j hpj]; simp [fsT]

/-- Total weight above a threshold. -/
noncomputable def capQ (γ : ℝ) (b : Fin m → ℝ) (θ : ℤ) : ℝ := ∑ i ∈ fsT b θ, wt γ b i

theorem capQ_pos (hm : 0 < m) (γ : ℝ) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) :
    0 < capQ γ b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  apply Finset.sum_pos (fun i _ => wt_pos γ b i)
  exact ⟨i0, by simp [fsT]; omega⟩

theorem lqFrac_eq (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j)
    (i : Fin m) :
    lqFrac γ top b p j i =
      if thrQ γ top b p j ≤ ex b i then wt γ b i / capQ γ b (thrQ γ top b p j) else 0 := by
  unfold lqFrac propShare
  rw [fs_lq_eq γ top b p j hpj]
  simp only [fsT, mem_filter, mem_univ, true_and]
  rfl

theorem lqFrac_nonneg (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hpj : 0 < p j) (i : Fin m) : 0 ≤ lqFrac γ top b p j i := by
  rw [lqFrac_eq γ top b p j hpj]
  split_ifs
  · exact div_nonneg (wt_pos γ b i).le (Finset.sum_nonneg (fun i _ => (wt_pos γ b i).le))
  · exact le_rfl

theorem lqFrac_sum (hm : 0 < m) (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ)
    (hpj : 0 < p j) : ∑ i, lqFrac γ top b p j i = 1 := by
  simp_rw [lqFrac_eq γ top b p j hpj]
  rw [← Finset.sum_filter]
  have : univ.filter (fun i => thrQ γ top b p j ≤ ex b i) = fsT b (thrQ γ top b p j) := rfl
  rw [this, ← Finset.sum_div]
  exact div_self (capQ_pos hm γ b _ (thrQ_le_top γ top b p j)).ne'

/-! ## Dependence on the earlier sizes only -/

theorem lqOK_congr (γ : ℝ) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l)
    (T : ℝ) : lqOK γ b p j T ↔ lqOK γ b q j T := by
  unfold lqOK
  have hs : ∀ k, ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l =
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < q l), q l := by
    intro k
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    rw [h l (mem_range.mp hl)]
  simp only [hs]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => h l hl ▸ h0 l hl, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => (h l hl).symm ▸ h0 l hl, h1⟩

theorem lqZ_congr (γ : ℝ) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) :
    lqZ γ b p j = lqZ γ b q j := by
  unfold lqZ
  congr 1
  ext z
  exact lqOK_congr γ b p q j h _

theorem thrQ_congr (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ)
    (h : ∀ l ≤ j, p l = q l) : thrQ γ top b p j = thrQ γ top b q j := by
  unfold thrQ
  rw [lqZ_congr γ b p q j (fun l hl => h l hl.le), h j le_rfl]

theorem lqFrac_congr (γ : ℝ) (top : Bool) (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ)
    (h : ∀ l ≤ j, p l = q l) : lqFrac γ top b p j = lqFrac γ top b q j := by
  unfold lqFrac lqLam
  rw [lqZ_congr γ b p q j (fun l hl => h l hl.le), h j le_rfl]

/-! ## Machine-side monotonicity of one job's share -/

theorem lqFrac_machine_mono (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (top : Bool)
    (β β' : Fin m → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (istar : Fin m) (a : ℤ) (ha : 0 ≤ a)
    (hs : ex β' istar = ex β istar + a) (ho : ∀ i, i ≠ istar → ex β' i = ex β i)
    (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l ≤ j, 0 < p l) :
    lqFrac γ top β p j istar ≤ lqFrac γ top β' p j istar := by
  have hpj : 0 < p j := hp j le_rfl
  have hdom : ∀ i, ex β i ≤ ex β' i := by
    intro i; by_cases hi : i = istar
    · subst hi; omega
    · rw [ho i hi]
  have hE := topEx_mono hm β β' hβ' hdom
  have hEcase : ex β' istar = topEx β' ∨ topEx β' = topEx β := by
    by_cases h : ex β' istar = topEx β'
    · exact Or.inl h
    · right
      obtain ⟨i0, h0⟩ := exists_ex_top hm β'
      have hi0 : i0 ≠ istar := by rintro rfl; exact h h0
      have := ex_le_top β hβ i0
      rw [ho i0 hi0] at h0
      omega
  have hK := numGroups_pos m
  have hz : 0 < j → lqZ γ β' p j ≤ lqZ γ β p j ∧ lqZ γ β p j - a ≤ lqZ γ β' p j := by
    intro hj
    have hpl : ∀ l < j, 0 < p l := fun l hl => hp l hl.le
    refine ⟨lqZ_dom hm hγ β β' hβ hβ' hdom p j hj hpl, ?_⟩
    set δ : Fin m → ℝ := fun i => (2 : ℝ) ^ a * β i with hδ
    have hδpos : ∀ i, 0 < δ i := fun i => mul_pos (two_zpow_pos' a) (hβ i)
    have hexδ : ∀ i, ex δ i = ex β i + a := fun i => log_zpow_mul a (hβ i)
    have h1 := lqZ_shift hm hγ β δ hβ hδpos a hexδ p j hj hpl
    have h2 := lqZ_dom hm hγ β' δ hβ' hδpos (fun i => by
      rw [hexδ i]; by_cases hi : i = istar
      · subst hi; omega
      · rw [ho i hi]; omega) p j hj hpl
    omega
  have hthr : thrQ γ top β p j ≤ thrQ γ top β' p j := by
    unfold thrQ
    by_cases hj : j = 0 ∨ top = true
    · simp only [hj, if_true]; exact hE
    · simp only [hj, if_false]
      push Not at hj
      have := (hz (Nat.pos_of_ne_zero hj.1)).1
      omega
  have hmem : thrQ γ top β p j ≤ ex β istar → thrQ γ top β' p j ≤ ex β' istar := by
    intro h
    have htop := thrQ_le_top γ top β' p j
    rcases hEcase with h1 | h1
    · omega
    · unfold thrQ at h ⊢
      by_cases hj : j = 0 ∨ top = true
      · simp only [hj, if_true] at h ⊢; omega
      · simp only [hj, if_false] at h ⊢
        push Not at hj
        have := (hz (Nat.pos_of_ne_zero hj.1)).2
        omega
  by_cases hin : thrQ γ top β p j ≤ ex β istar
  · have hin' := hmem hin
    rw [lqFrac_eq γ top β p j hpj, lqFrac_eq γ top β' p j hpj, if_pos hin, if_pos hin']
    set C := capQ γ β (thrQ γ top β p j) with hC
    set C' := capQ γ β' (thrQ γ top β' p j) with hC'
    have hm1 : istar ∈ fsT β (thrQ γ top β p j) := by simp [fsT]; exact hin
    have hm2 : istar ∈ fsT β' (thrQ γ top β' p j) := by simp [fsT]; exact hin'
    have hCsplit : C = wt γ β istar + ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
      rw [hC, capQ]; exact (Finset.add_sum_erase _ _ hm1).symm
    have hC'split : C' = wt γ β' istar +
        ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i := by
      rw [hC', capQ]; exact (Finset.add_sum_erase _ _ hm2).symm
    have hrest : ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i ≤
        ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
      calc ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β' i
          = ∑ i ∈ (fsT β' (thrQ γ top β' p j)).erase istar, wt γ β i := by
            apply Finset.sum_congr rfl; intro i hi
            unfold wt; rw [ho i (Finset.ne_of_mem_erase hi)]
        _ ≤ ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_erase, fsT, mem_filter, mem_univ, true_and] at hi ⊢
              refine ⟨hi.1, ?_⟩
              have := ho i hi.1
              omega
            · intro i _ _; exact (wt_pos γ β i).le
    set A := wt γ β istar
    set A' := wt γ β' istar
    set R := ∑ i ∈ (fsT β (thrQ γ top β p j)).erase istar, wt γ β i
    have hA : 0 < A := wt_pos γ β istar
    have hAA : A ≤ A' := zr_mono hγ.le (hdom istar)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (wt_pos γ β i).le)
    have hCpos : 0 < C := by rw [hCsplit]; linarith
    have hC'pos : 0 < C' := capQ_pos hm γ β' _ (thrQ_le_top γ top β' p j)
    rw [div_le_div_iff₀ hCpos hC'pos]
    have : C' ≤ A' + R := by rw [hC'split]; linarith
    rw [hCsplit]
    nlinarith
  · rw [lqFrac_eq γ top β p j hpj, if_neg hin]
    exact lqFrac_nonneg γ top β' p j hpj istar

/-! ## Averages over shrinking sets -/

theorem avg_anti_gen {ι : Type*} [DecidableEq ι] (S S' : Finset ι) (hsub : S' ⊆ S)
    (w v : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (hS' : S'.Nonempty)
    (hsep : ∀ i ∈ S', ∀ k ∈ S \ S', v i ≤ v k) :
    (∑ i ∈ S', w i * v i) / (∑ i ∈ S', w i) ≤ (∑ i ∈ S, w i * v i) / (∑ i ∈ S, w i) := by
  have hW' : 0 < ∑ i ∈ S', w i := Finset.sum_pos (fun i hi => hw i (hsub hi)) hS'
  set N' := ∑ i ∈ S', w i * v i
  set W' := ∑ i ∈ S', w i
  set NR := ∑ i ∈ S \ S', w i * v i
  set WR := ∑ i ∈ S \ S', w i
  have hN : ∑ i ∈ S, w i * v i = NR + N' := (Finset.sum_sdiff hsub).symm
  have hW : ∑ i ∈ S, w i = WR + W' := (Finset.sum_sdiff hsub).symm
  have hWR : 0 ≤ WR := Finset.sum_nonneg (fun i hi => (hw i (Finset.sdiff_subset hi)).le)
  have key : N' * WR ≤ NR * W' := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := S') (t := S \ S')]
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro k hk
    have := hsep k hk i hi
    have h1 := hw i (Finset.sdiff_subset hi)
    have h2 := hw k (hsub hk)
    nlinarith [mul_pos h1 h2]
  rw [hN, hW, div_le_div_iff₀ hW' (by linarith)]
  nlinarith

end LqProof

end

-- ===== Solutions.Work.LqB =====
section
/-!
# The `ℓq` mechanism: the online algorithm (validity, law, expected loads, monotonicity)
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-! ## Rounding to powers of `2^d` -/

theorem dRound_pos (d : ℕ) (s : ℝ) : 0 < dRound d s := two_zpow_pos' _

theorem ex_dRound (d : ℕ) (s : ℝ) : Int.log 2 (dRound d s) = (d : ℤ) * (Int.log 2 s / d) := by
  have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) ((d : ℤ) * (Int.log 2 s / d))
  simpa [dRound] using this

theorem ex_dRound_mono {d : ℕ} (hd : 1 ≤ d) {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') :
    Int.log 2 (dRound d s) ≤ Int.log 2 (dRound d s') := by
  rw [ex_dRound, ex_dRound]
  have h1 := Int.log_mono_right (b := 2) hs h
  have h2 : Int.log 2 s / d ≤ Int.log 2 s' / d := Int.ediv_le_ediv (by omega) h1
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem dRound_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : dRound d s ≤ s := by
  have h1 : (d : ℤ) * (Int.log 2 s / d) ≤ Int.log 2 s := by
    have e := Int.emod_add_mul_ediv (Int.log 2 s) d
    have h0 := Int.emod_nonneg (Int.log 2 s) (by omega : (d : ℤ) ≠ 0)
    linarith
  exact le_trans ((zpow_le_zpow_iff' _ _).mpr h1) (roundSpeed_le hs)

theorem lt_dRound {d : ℕ} (hd : 1 ≤ d) (s : ℝ) : s < (2 : ℝ) ^ (d : ℤ) * dRound d s := by
  have h1 : Int.log 2 s + 1 ≤ (d : ℤ) + (d : ℤ) * (Int.log 2 s / d) := by
    have e := Int.emod_add_mul_ediv (Int.log 2 s) d
    have h0 := Int.emod_lt_of_pos (Int.log 2 s) (by omega : (0 : ℤ) < d)
    linarith
  have h2 := lt_two_roundSpeed s
  have h3 : 2 * roundSpeed s ≤ (2 : ℝ) ^ (d : ℤ) * dRound d s := by
    rw [roundSpeed_eq, dRound, ← zpow_add₀ (by norm_num)]
    calc (2 : ℝ) * (2 : ℝ) ^ Int.log 2 s = (2 : ℝ) ^ (Int.log 2 s + 1) := by
          rw [zpow_add_one₀ (by norm_num)]; ring
      _ ≤ (2 : ℝ) ^ ((d : ℤ) + (d : ℤ) * (Int.log 2 s / d)) := (zpow_le_zpow_iff' _ _).mpr h1
  linarith

/-- Rounded exponents separate the true speeds. -/
theorem lt_of_ex_dRound_lt {d : ℕ} (hd : 1 ≤ d) {s s' : ℝ} (hs' : 0 < s')
    (h : Int.log 2 (dRound d s) < Int.log 2 (dRound d s')) : s < s' := by
  by_contra hc
  push Not at hc
  have := ex_dRound_mono hd hs' hc
  omega

/-! ## The algorithm -/

/-- The fractional allocation of `lqAlg` on a finite size sequence. -/
noncomputable def lqX (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j => lqFrac γ top (fun i => dRound d (b i)) (extendSeq p) j.val i

theorem lqAlg_valid (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) :
    IsValid (lqAlg γ d top (m := m)) := by
  intro b hb j pre past hpre
  have hpj : 0 < extendSeq pre j := extendSeq_pos pre hpre j (by omega)
  exact ⟨fun i => lqFrac_nonneg γ top _ _ j hpj i, lqFrac_sum hm γ top _ _ j hpj⟩

theorem outcomeProb_lq (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (ω : Fin n → Fin m) :
    outcomeProb (lqAlg γ d top (m := m)) b p ω = roundProb (lqX γ d top b p) ω := by
  unfold outcomeProb roundProb lqX lqAlg
  apply Finset.prod_congr rfl
  intro j _
  simp only
  rw [lqFrac_congr γ top _ (extendSeq (prefixOf p j)) (extendSeq p) j.val
    (fun l hl => extendSeq_prefixOf p j l hl)]

theorem lqX_frac_alloc (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) : IsFracAlloc (lqX γ d top b p) :=
  ⟨fun i j => lqFrac_nonneg γ top _ _ j.val (extendSeq_pos p hp j.val j.isLt) i,
   fun j => lqFrac_sum hm γ top _ _ j.val (extendSeq_pos p hp j.val j.isLt)⟩

/-- Expected load of the independent rounding: `E[L_i] = ∑_j p_j x_ij`. -/
theorem expLoad_lq (hm : 0 < m) (γ : ℝ) (d : ℕ) (top : Bool) {n : ℕ} (b : Fin m → ℝ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (lqAlg γ d top (m := m)) b p i = ∑ j, p j * lqX γ d top b p i j := by
  have hx : ∀ j, ∑ i, lqX γ d top b p i j = 1 := (lqX_frac_alloc hm γ d top b p hp).2
  unfold expLoad
  simp_rw [outcomeProb_lq]
  unfold load roundProb
  have e : ∀ ω : Fin n → Fin m, (∏ k, lqX γ d top b p (ω k) k) *
      ∑ j ∈ univ.filter (fun j => ω j = i), p j =
      ∑ j, p j * ((∏ k, lqX γ d top b p (ω k) k) * (if ω j = i then 1 else 0)) := by
    intro ω
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_prod_marg _ hx j i]

theorem lqAlg_machineMonotone (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 1 ≤ d)
    (top : Bool) : MachineMonotone (lqAlg γ d top (m := m)) := by
  intro n p hp b hb i σ σ' hσ hσσ'
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  set β := Function.update b i σ with hβdef
  set β' := Function.update b i σ' with hβ'def
  rw [expLoad_lq hm γ d top β p hp i, expLoad_lq hm γ d top β' p hp i]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  unfold lqX
  set R : Fin m → ℝ := fun k => dRound d (β k) with hR
  set R' : Fin m → ℝ := fun k => dRound d (β' k) with hR'
  have hle : ex R i ≤ ex R' i := by
    unfold ex; simp only [R, R', β, β', Function.update_self]
    exact ex_dRound_mono hd hσ hσσ'
  apply lqFrac_machine_mono hm hγ top R R' (fun k => dRound_pos d _) (fun k => dRound_pos d _) i
    (ex R' i - ex R i) (by omega) (by ring)
  · intro k hk; simp [ex, R, R', β, β', hk]
  · intro l hl; exact extendSeq_pos p hp l (by omega)

theorem lqAlg_jobMonotone (hm : 0 < m) (γ : ℝ) {d : ℕ} (hd : 1 ≤ d) (top : Bool) :
    JobMonotone (lqAlg γ d top (m := m)) := by
  intro b hb j pre hpre past t t' ht htt'
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  set R : Fin m → ℝ := fun k => dRound d (b k) with hR
  set q := extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) with hq
  set q' := extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ) with hq'
  have hqj : q j = t := extendSeq_snoc_last pre t
  have hq'j : q' j = t' := extendSeq_snoc_last pre t'
  have hqq : ∀ l < j, q l = q' l := by
    intro l hl; rw [hq, hq', extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl]
  have hut : ∀ (r : ℝ) (qq : ℕ → ℝ), qq = extendSeq (Fin.snoc pre r : Fin (j + 1) → ℝ) →
      0 < r → unitTime (lqAlg γ d top (m := m)) b j pre past r =
        (∑ i ∈ fsT R (thrQ γ top R qq j), wt γ R i * (1 / b i)) /
          (∑ i ∈ fsT R (thrQ γ top R qq j), wt γ R i) := by
    intro r qq hqq' hr
    have hqqj : qq j = r := by rw [hqq']; exact extendSeq_snoc_last pre r
    unfold unitTime lqAlg
    change ∑ i, lqFrac γ top R (extendSeq (Fin.snoc pre r : Fin (j + 1) → ℝ)) j i / b i = _
    rw [← hqq']
    simp_rw [lqFrac_eq γ top R qq j (by rw [hqqj]; exact hr)]
    have e : ∀ x : Fin m, (if thrQ γ top R qq j ≤ ex R x then
        wt γ R x / capQ γ R (thrQ γ top R qq j) else 0) / b x =
        if thrQ γ top R qq j ≤ ex R x then
          wt γ R x * (1 / b x) / capQ γ R (thrQ γ top R qq j) else 0 := by
      intro x; split_ifs
      · field_simp
      · simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_div]
    rfl
  rw [hut t' q' hq' ht', hut t q hq ht]
  have hthr : thrQ γ top R q j ≤ thrQ γ top R q' j := by
    unfold thrQ
    by_cases hj : j = 0 ∨ top = true
    · simp [hj]
    · rw [if_neg hj, if_neg hj]
      rw [lqZ_congr γ R q q' j hqq, hqj, hq'j]
      have := Int.clog_mono_right (b := 2) ht htt'
      omega
  apply avg_anti_gen
  · intro i hi
    simp only [fsT, mem_filter, mem_univ, true_and] at hi ⊢; omega
  · intro i _; exact wt_pos γ R i
  · obtain ⟨i0, h0⟩ := exists_ex_top hm R
    exact ⟨i0, by simp only [fsT, mem_filter, mem_univ, true_and]; rw [h0];
                  exact thrQ_le_top γ top R q' j⟩
  · intro i hi k hk
    simp only [Finset.mem_sdiff, fsT, mem_filter, mem_univ, true_and, not_le] at hi hk
    have hlt : ex R k < ex R i := by omega
    have hbk : b k < b i := lt_of_ex_dRound_lt hd (hb i) hlt
    exact one_div_le_one_div_of_le (hb k) hbk.le

end LqProof

end

-- ===== Solutions.Work.LqTop =====
section
/-!
# `lqMech`: truthfulness, and the `q = 1` case (`top = true`)
-/

open OnlineSelfishLB Finset CMProof

namespace LqProof

variable {m : ℕ}

/-- Validity and both truthfulness properties of `lqMech γ d top`. -/
theorem lq_truth (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 1 ≤ d) (top : Bool) :
    IsValid (lqMech γ d top m).alg ∧
      MachineTruthful (lqMech γ d top m).alg (lqMech γ d top m).pay ∧
      JobTruthful (lqMech γ d top m).alg (lqMech γ d top m).fee :=
  ⟨lqAlg_valid hm γ d top, atPay_truthful _ (lqAlg_machineMonotone hm hγ hd top),
    myersonFee_truthful _ (lqAlg_valid hm γ d top) (lqAlg_jobMonotone hm γ hd top)⟩

/-- A bound holding on every outcome of positive probability bounds the expectation, and
holds with probability one. -/
theorem det_bound {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : IsFracAlloc x)
    (f : (Fin n → Fin m) → ℝ) (B : ℝ) (h : ∀ ω, 0 < roundProb x ω → f ω ≤ B) :
    ∑ ω, roundProb x ω * f ω ≤ B ∧ 1 ≤ ∑ ω ∈ univ.filter (fun ω => f ω ≤ B), roundProb x ω := by
  have hP0 : ∀ ω, 0 ≤ roundProb x ω := roundProb_nonneg' x hx.1
  have hP1 : ∑ ω, roundProb x ω = 1 := roundProb_sum x hx.2
  constructor
  · calc ∑ ω, roundProb x ω * f ω ≤ ∑ ω, roundProb x ω * B := by
          apply Finset.sum_le_sum; intro ω _
          rcases (hP0 ω).lt_or_eq with hpos | hz
          · exact mul_le_mul_of_nonneg_left (h ω hpos) (hP0 ω)
          · rw [← hz]; simp
      _ = B := by rw [← Finset.sum_mul, hP1, one_mul]
  · classical
    have hs := Finset.sum_filter_add_sum_filter_not univ (fun ω => f ω ≤ B)
      (fun ω => roundProb x ω)
    have hz : ∑ ω ∈ univ.filter (fun ω => ¬ f ω ≤ B), roundProb x ω = 0 := by
      apply Finset.sum_eq_zero; intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      rcases (hP0 ω).lt_or_eq with hpos | hz
      · exact absurd (h ω hpos) hω
      · exact hz.symm
    rw [hP1, hz, add_zero] at hs
    rw [hs]

theorem roundProb_pos_each {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (ω : Fin n → Fin m) (h : 0 < roundProb x ω) (j : Fin n) : 0 < x (ω j) j := by
  rcases (hx (ω j) j).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have : roundProb x ω = 0 := by
      unfold roundProb
      exact Finset.prod_eq_zero (mem_univ j) h1.symm
    linarith

theorem lqNorm_one (v : Fin m → ℝ) : lqNorm 1 v = ∑ i, |v i| := by
  unfold lqNorm; simp

/-- `OPT_1 ≥ ∑ p / S` when every speed is below `S`. -/
theorem opt1_ge (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (S : ℝ) (hS : ∀ i, s i ≤ S) : (∑ j, p j) / S ≤ optLq 1 s p := by
  have : Nonempty (Fin n → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  have hS0 : 0 < S := lt_of_lt_of_le (hs ⟨0, hm⟩) (hS _)
  unfold optLq
  apply le_ciInf
  intro A
  rw [lqNorm_one, sum_eq_sum_load p A, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have hl : 0 ≤ load p A i := Finset.sum_nonneg (fun j _ => (hp j).le)
  unfold completion
  rw [abs_of_nonneg (div_nonneg hl (hs i).le)]
  exact div_le_div_of_nonneg_left hl (hs i) (hS i)

/-- The `q = 1` mechanism: every outcome has `ℓ1` objective at most `2^{d+1} OPT_1`. -/
theorem top_det (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (ω : Fin n → Fin m)
    (hω : 0 < roundProb (lqX 1 d true s p) ω) :
    lqNorm 1 (completion s p ω) ≤ (2 : ℝ) ^ (d + 1) * optLq 1 s p := by
  set R : Fin m → ℝ := fun i => dRound d (s i) with hR
  have hRpos : ∀ i, 0 < R i := fun i => dRound_pos d _
  set E := topEx R with hE
  have hfa := lqX_frac_alloc hm 1 d true s p hp
  have hpos := roundProb_pos_each _ hfa.1 ω hω
  -- every used machine is in the top group
  have htop : ∀ j, E ≤ ex R (ω j) := by
    intro j
    have h := hpos j
    unfold lqX at h
    rw [lqFrac_eq 1 true R _ j.val (extendSeq_pos p hp j.val j.isLt)] at h
    split_ifs at h with hc
    · unfold thrQ at hc; simpa using hc
    · exact absurd h (lt_irrefl _)
  have hEp := two_zpow_pos' E
  -- speeds are below `S = 2^d 2^{E+1}`
  set S : ℝ := (2 : ℝ) ^ (d : ℤ) * (2 : ℝ) ^ (E + 1) with hSdef
  have hS : ∀ i, s i ≤ S := by
    intro i
    have h1 := lt_dRound hd (s i)
    have h2 := b_lt R i
    have h3 : (2 : ℝ) ^ (ex R i + 1) ≤ (2 : ℝ) ^ (E + 1) :=
      (zpow_le_zpow_iff' _ _).mpr (by have := ex_le_top R hRpos i; omega)
    have h4 : R i ≤ (2 : ℝ) ^ (E + 1) := le_trans h2.le h3
    have := two_zpow_pos' (d : ℤ)
    have : (2 : ℝ) ^ (d : ℤ) * dRound d (s i) ≤ S := mul_le_mul_of_nonneg_left h4 this.le
    linarith
  have hopt := opt1_ge hm s p hs hp S hS
  have hS0 : 0 < S := by positivity
  -- the objective is at most `∑ p / 2^E`
  have hobj : lqNorm 1 (completion s p ω) ≤ (∑ j, p j) / (2 : ℝ) ^ E := by
    rw [lqNorm_one, sum_eq_sum_load p ω, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hl : 0 ≤ load p ω i := Finset.sum_nonneg (fun j _ => (hp j).le)
    unfold completion
    rw [abs_of_nonneg (div_nonneg hl (hs i).le)]
    rcases hl.lt_or_eq with hl' | hl'
    · -- some job sits on `i`
      obtain ⟨j, hj, -⟩ := Finset.exists_lt_of_sum_lt (s := univ.filter (fun j => ω j = i))
        (f := fun _ => (0 : ℝ)) (g := p) (by simpa [load] using hl')
      simp only [mem_filter, mem_univ, true_and] at hj
      have h1 := htop j
      rw [hj] at h1
      have h2 : (2 : ℝ) ^ E ≤ s i := by
        calc (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ex R i := (zpow_le_zpow_iff' _ _).mpr h1
          _ ≤ R i := two_ex_le R hRpos i
          _ ≤ s i := dRound_le hd (hs i)
      exact div_le_div_of_nonneg_left hl hEp h2
    · rw [← hl']; simp
  have e : (∑ j, p j) / (2 : ℝ) ^ E = (2 : ℝ) ^ (d + 1) * ((∑ j, p j) / S) := by
    rw [hSdef, zpow_add_one₀ (by norm_num), zpow_natCast]
    field_simp
    ring
  calc lqNorm 1 (completion s p ω) ≤ (∑ j, p j) / (2 : ℝ) ^ E := hobj
    _ = (2 : ℝ) ^ (d + 1) * ((∑ j, p j) / S) := e
    _ ≤ (2 : ℝ) ^ (d + 1) * optLq 1 s p := mul_le_mul_of_nonneg_left hopt (by positivity)

theorem lqTop_main :
    ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (lqMech 1 d true m).alg ∧
        MachineTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).pay ∧
        JobTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (lqMech 1 d true m).alg s p (fun ω => lqNorm 1 (completion s p ω)) ≤
              C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (lqMech 1 d true m).alg s p
                (fun ω => lqNorm 1 (completion s p ω) ≤
                  C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                    (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p) := by
  intro d hd
  refine ⟨(2 : ℝ) ^ (d + 1), by positivity, ?_⟩
  intro m hm
  obtain ⟨h1, h2, h3⟩ := lq_truth hm (γ := 1) one_pos hd true
  refine ⟨h1, h2, h3, ?_⟩
  intro n s p hs hp
  have hfa := lqX_frac_alloc hm 1 d true s p hp
  set ℓ := Real.logb 2 m + 1 with hℓ
  have hℓ1 : 1 ≤ ℓ := logb_add_one_pos hm
  have em : (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) = 1 := by norm_num
  have el : 1 ≤ ℓ ^ (1 + 1 / (1 : ℝ) ^ 2) := Real.one_le_rpow hℓ1 (by norm_num)
  have hO0 : 0 ≤ optLq 1 s p := by
    have := opt1_ge hm s p hs hp (s ⟨0, hm⟩ + ∑ i, s i) (fun i => by
      have := Finset.single_le_sum (f := s) (fun i _ => (hs i).le) (mem_univ i)
      have := hs ⟨0, hm⟩; linarith)
    refine le_trans ?_ this
    apply div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le))
    have := hs ⟨0, hm⟩
    have := Finset.sum_nonneg (fun i (_ : i ∈ univ) => (hs i).le)
    linarith
  set B := (2 : ℝ) ^ (d + 1) * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) * ℓ ^ (1 + 1 / (1 : ℝ) ^ 2) *
    optLq 1 s p with hB
  have hdet : ∀ ω, 0 < roundProb (lqX 1 d true s p) ω → lqNorm 1 (completion s p ω) ≤ B := by
    intro ω hω
    refine le_trans (top_det hm hd s p hs hp ω hω) ?_
    rw [hB, em, mul_one]
    have : (2 : ℝ) ^ (d + 1) * optLq 1 s p ≤ (2 : ℝ) ^ (d + 1) * optLq 1 s p * ℓ ^ (1 + 1 / (1 : ℝ) ^ 2) :=
      le_mul_of_one_le_right (by positivity) el
    calc (2 : ℝ) ^ (d + 1) * optLq 1 s p
        ≤ (2 : ℝ) ^ (d + 1) * optLq 1 s p * ℓ ^ (1 + 1 / (1 : ℝ) ^ 2) := this
      _ = (2 : ℝ) ^ (d + 1) * ℓ ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p := by ring
  obtain ⟨hE, hP⟩ := det_bound _ hfa _ B hdet
  have hprob : ∀ ω, outcomeProb (lqMech 1 d true m).alg s p ω = roundProb (lqX 1 d true s p) ω :=
    fun ω => outcomeProb_lq 1 d true s p ω
  constructor
  · unfold expObj; simp_rw [hprob]; exact hE
  · unfold probEvent; simp_rw [hprob]
    have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
    linarith

end LqProof

end


open OnlineSelfishLB in
theorem solution :
    ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      IsValid (lqMech 1 d true m).alg ∧
        MachineTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).pay ∧
        JobTruthful (lqMech 1 d true m).alg (lqMech 1 d true m).fee ∧
        ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
          expObj (lqMech 1 d true m).alg s p (fun ω => lqNorm 1 (completion s p ω)) ≤
              C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p ∧
            1 - 1 / (m : ℝ) ^ 2 ≤
              probEvent (lqMech 1 d true m).alg s p
                (fun ω => lqNorm 1 (completion s p ω) ≤
                  C * (m : ℝ) ^ ((1 / (1 : ℝ)) * (1 - 1 / 1)) *
                    (Real.logb 2 m + 1) ^ (1 + 1 / (1 : ℝ) ^ 2) * optLq 1 s p) :=
  LqProof.lqTop_main
