-- Prove2me | solution 1 for CommutativeRankNC.Approximation.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:43:22.208383+00:00
-- url     : https://prove2.me/submissions/02f1b58f-ae24-4175-bb7e-d4ad94f4632c

import Theorems.hex_a8.hex_75.Thm_CommutativeRankNC_Approximation_theorem_5_4
import Theorems.hex_6a.hex_af.Thm_CommutativeRankNC_Approximation_Aux_CIRC
import Definitions.hex_ba.hex_64.Def_CommutativeRankNC_Approximation_BooleanNC
import Definitions.hex_1d.hex_3f.Def_CommutativeRankNC_Approximation_RationalInput
namespace CommutativeRankNC.Approximation
theorem glue_firstMax_foldl {n : ℕ} (P : QMatrix n → Prop) (t : List (QMatrix n)) (a : QMatrix n)
    (ha : P a) (ht : ∀ x ∈ t, P x) :
    P (t.foldl (fun best c => if minorRank best < minorRank c then c else best) a) := by
  induction t generalizing a with
  | nil => simpa using ha
  | cons y t ih =>
    simp only [List.foldl_cons]
    apply ih
    · split_ifs
      · exact ht y (by simp)
      · exact ha
    · exact fun x hx => ht x (by simp [hx])
theorem glue_firstMaxRank_prop {n : ℕ} (P : QMatrix n → Prop) (l : List (QMatrix n))
    (h0 : P 0) (hl : ∀ x ∈ l, P x) : P (firstMaxRank l) := by
  cases l with
  | nil => simpa [firstMaxRank] using h0
  | cons a t => exact glue_firstMax_foldl P t a (hl a (by simp)) (fun x hx => hl x (by simp [hx]))
theorem glue_pencilEval_mem {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℚ) :
    pencilEval B a ∈ matrixSpace B := by
  unfold pencilEval matrixSpace
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
theorem glue_iterate_mem {n m : ℕ} (k : ℕ) (B : Fin m → QMatrix n) (j : ℕ) :
    iterateMatrix k B j ∈ matrixSpace B := by
  induction j with
  | zero =>
    unfold iterateMatrix initialMatrix
    apply glue_firstMaxRank_prop (· ∈ matrixSpace B) _ (Submodule.zero_mem _)
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact glue_pencilEval_mem _ _
  | succ j ih =>
    unfold iterateMatrix updateMatrix
    apply glue_firstMaxRank_prop (· ∈ matrixSpace B) _ (Submodule.zero_mem _)
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨b, -, l, -, rfl⟩ := hx
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (glue_pencilEval_mem _ _))
theorem glue_rank_smul {n : ℕ} (s : ℚ) (hs : s ≠ 0) (M : QMatrix n) : (s • M).rank = M.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hs)
theorem glue_schedule_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : roundSchedule k a ≤ roundSchedule k b := by
  unfold roundSchedule
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
theorem glue_len_ge {n m : ℕ} (B : Fin m → QMatrix n) : n ≤ (encodeInput B).length := by
  unfold encodeInput
  simp only [List.length_append, List.length_replicate]
  omega
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 3 F ∧
      ∀ (n m : ℕ) (B : Fin m → QMatrix n),
        ∃ A : QMatrix n, A ∈ matrixSpace B ∧
          (1 - ε) * (commutativeRank B : ℝ) ≤ (A.rank : ℝ) ∧
          EncodesMatrix (booleanEval (F (encodeInput B).length) (encodeInput B)) A := by
  set k : ℕ := ⌈1 / ε⌉₊ + 1 with hkdef
  have hk : 0 < k := by omega
  obtain ⟨F, hF, hFenc⟩ := Aux.CIRC k hk
  obtain ⟨-, -, C, -, h54⟩ := theorem_5_4 k hk
  refine ⟨F, hF, fun n m B => ?_⟩
  obtain ⟨s, hs, henc⟩ := hFenc n m B
  set N := (encodeInput B).length
  refine ⟨s • iterateMatrix k B (roundSchedule k N),
    Submodule.smul_mem _ _ (glue_iterate_mem k B _), ?_, henc⟩
  rw [glue_rank_smul s hs]
  obtain ⟨-, hrank, hmono, -⟩ := (h54 n).2.2 m B
  have hmono' : (iterateMatrix k B (roundSchedule k n)).rank ≤
      (iterateMatrix k B (roundSchedule k N)).rank :=
    monotone_nat_of_le_succ hmono (glue_schedule_mono k (glue_len_ge B))
  have hc : (0:ℝ) ≤ commutativeRank B := Nat.cast_nonneg _
  have hkε : 1 - ε ≤ (k:ℝ) / ((k:ℝ) + 1) := by
    have hk1 : (1:ℝ) / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
    have hkr : (k:ℝ) = ⌈1 / ε⌉₊ + 1 := by rw [hkdef]; push_cast; ring
    have hkpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
    rw [le_div_iff₀ hkpos]
    have : 1 ≤ ε * ((k:ℝ) + 1) := by
      rw [div_le_iff₀ hε] at hk1
      nlinarith
    nlinarith
  calc (1 - ε) * (commutativeRank B : ℝ) ≤ (k:ℝ) / ((k:ℝ)+1) * commutativeRank B :=
        mul_le_mul_of_nonneg_right hkε hc
    _ ≤ (iterateMatrix k B (roundSchedule k n)).rank := hrank
    _ ≤ (iterateMatrix k B (roundSchedule k N)).rank := by exact_mod_cast hmono'
