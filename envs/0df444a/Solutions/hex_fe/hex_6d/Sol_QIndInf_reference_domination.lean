-- Prove2me | solution 1 for QIndInf.reference_domination
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-19T03:42:02.771371+00:00
-- url     : https://prove2.me/submissions/4213a036-fe79-4251-9606-c204c12d647e

import Mathlib
import Definitions.hex_38.hex_84.Def_QIndInf_refState

set_option autoImplicit false

open scoped ComplexOrder

open QIndInf

/-! Outline for `solution` (Eq. 58): the constant is `c = 2`.
The reference state is the uniform mixture over the finite set `programs s` of the (by hypothesis)
density-operator member states; the three conjuncts follow from the card of `programs s`,
linearity of `traceLast` in the last register, and two general algebraic facts about uniform
mixtures of PSD matrices.
-/

namespace P2MHole01_875a343d
/-- Sum of the geometric series: `∑_{l ≤ s} 2^l = 2^{s+1} − 1`. -/
lemma sum_pow2_range (s : ℕ) : ∑ l ∈ Finset.range (s + 1), 2 ^ l = 2 ^ (s + 1) - 1 := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ (fun l => 2 ^ l) (k + 1), ih]
    ring_nf
    omega

/-- The level sets of `programs`, i.e. programs of a given length `l`, are pairwise disjoint. -/
lemma programs_biUnion_pairwiseDisjoint (s : ℕ) :
    ((Finset.range (s + 1)) : Set ℕ).PairwiseDisjoint
      fun l => (Finset.univ : Finset (Fin l → Bool)).image List.ofFn := by
  intro l1 _ l2 _ hne
  intro a ha1 ha2
  intro b hb
  have sub1 : ∀ x ∈ a, x ∈ (Finset.univ : Finset (Fin l1 → Bool)).image List.ofFn := Finset.subset_def.mp ha1
  have sub2 : ∀ x ∈ a, x ∈ (Finset.univ : Finset (Fin l2 → Bool)).image List.ofFn := Finset.subset_def.mp ha2
  rcases Finset.mem_image.mp (sub1 b hb) with ⟨a1, _, h1⟩
  have hb1 : b.length = l1 := by rw [<-h1]; exact List.length_ofFn
  rcases Finset.mem_image.mp (sub2 b hb) with ⟨a2, _, h2⟩
  have hb2 : b.length = l2 := by rw [<-h2]; exact List.length_ofFn
  omega

/-- The number of programs of length exactly `l` is `2^l`. -/
lemma programs_level_card (l : ℕ) :
    ((Finset.univ : Finset (Fin l → Bool)).image List.ofFn).card = 2 ^ l := by
  rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin l → Bool)) List.ofFn_injective,
      Finset.card_univ]
  calc
    Fintype.card (Fin l → Bool) = ∏ i : Fin l, Fintype.card Bool := by rw [Fintype.card_pi]
    _ = 2 ^ l := by
      simp [Fintype.card_bool, Fintype.card_fin]

theorem solution (s : ℕ) : (programs s).card = (2 : ℕ) ^ (s + (1 : ℕ)) - (1 : ℕ) := by
  dsimp [programs]
  rw [Finset.card_biUnion (programs_biUnion_pairwiseDisjoint s)]
  have hcard : ∑ l ∈ Finset.range (s + 1), ((Finset.univ : Finset (Fin l → Bool)).image List.ofFn).card =
      ∑ l ∈ Finset.range (s + 1), 2 ^ l := by
    congr
    funext l
    exact programs_level_card l
  rw [hcard, sum_pow2_range]
end P2MHole01_875a343d

/-- Step 1: the number of programs of length at most `s` is `2^{s+1} - 1`
(sum over `l ≤ s` of the `2^l` bit strings of length `l`). -/
lemma programs_card (s : ℕ) : (programs s).card = 2 ^ (s + 1) - 1 := by
  (first | exact P2MHole01_875a343d.solution s | (apply P2MHole01_875a343d.solution <;> assumption))

namespace P2MHole02_2da2fb91
theorem solution (s : ℕ) : (0 : ℕ) < (programs s).card := by
  apply Finset.card_pos.mpr
  exact ⟨[], by simp [programs]⟩
end P2MHole02_2da2fb91

/-- Step 2: `programs s` is nonempty (from Step 1), so the mixing weight `|programs s|⁻¹` is a
genuine inverse. -/
lemma programs_nonempty (s : ℕ) : 0 < (programs s).card := by
  (first | exact P2MHole02_2da2fb91.solution s | (apply P2MHole02_2da2fb91.solution <;> assumption))

namespace P2MHole03_484d9156
open Matrix

-- The trace of the uniform average is one.
lemma trace_of_uniform_average {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M] (S : Finset ι) (hS : 0 < S.card) (f : ι → Matrix M M ℂ) (hf : ∀ i ∈ S, (f i).trace = 1) :
    (((S.card : ℂ)⁻¹) • (∑ i ∈ S, f i)).trace = 1 := by
  have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  calc
    (((S.card : ℂ)⁻¹) • (∑ i ∈ S, f i)).trace
        = (S.card : ℂ)⁻¹ • (∑ i ∈ S, f i).trace := by rw [trace_smul]
    _ = (S.card : ℂ)⁻¹ • ∑ i ∈ S, (f i).trace := by rw [trace_sum]
    _ = (S.card : ℂ)⁻¹ • ∑ i ∈ S, (1 : ℂ) := by
      rw [Finset.sum_congr rfl (fun i hi => (hf i hi).symm)]
    _ = (S.card : ℂ)⁻¹ * (S.card : ℂ) := by
      rw [Finset.sum_const]
      ring
    _ = 1 := by
      field_simp [hne]

-- The sum of Hermitian matrices in the family is Hermitian.
lemma hermitian_of_family_sum {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M] (S : Finset ι) (f : ι → Matrix M M ℂ) (hf : ∀ i ∈ S, (f i).IsHermitian) :
    (∑ i ∈ S, f i).IsHermitian := by
  have hT : ∀ T : Finset ι, (∀ x ∈ T, (f x).IsHermitian) → (∑ x ∈ T, f x).IsHermitian := by
    intro T
    refine Finset.induction ?_ ?_ T
    · intro _
      simp
    · intro i s hi hs hT'
      rw [Finset.sum_insert hi]
      exact Matrix.IsHermitian.add (hT' i (Finset.mem_insert_self i s)) (hs (fun x hx => hT' x (Finset.mem_insert_of_mem hx)))
  exact hT S (fun x hx => hf x hx)

-- The sum of PSD matrices in the family is PSD, and positive scalars preserve PSD.
lemma psd_of_family_sum {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M] (S : Finset ι) (hS : 0 < S.card) (f : ι → Matrix M M ℂ) (hf : ∀ i ∈ S, (f i).PosSemidef) :
    (((S.card : ℂ)⁻¹) • (∑ i ∈ S, f i)).PosSemidef := by
  have hsum : (∑ i ∈ S, f i).PosSemidef := by
    have hT : ∀ T : Finset ι, (∀ x ∈ T, (f x).PosSemidef) → (∑ x ∈ T, f x).PosSemidef := by
      intro T
      refine Finset.induction ?_ ?_ T
      · intro _
        simp [Matrix.PosSemidef]
      · intro i s hi hs hT'
        rw [Finset.sum_insert hi]
        exact Matrix.PosSemidef.add (hT' i (Finset.mem_insert_self i s)) (hs (fun x hx => hT' x (Finset.mem_insert_of_mem hx)))
    exact hT S (fun x hx => hf x hx)
  have h0 : 0 ≤ (S.card : ℂ)⁻¹ := by
    positivity
  exact Matrix.PosSemidef.smul hsum h0

theorem solution {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M] (S : Finset ι) (hS : 0 < S.card) (f : ι → Matrix M M ℂ) (hf : ∀ i ∈ S, WildeQIT.IsDensityOperator (f i)) : WildeQIT.IsDensityOperator (((S.card : ℂ)⁻¹) • (∑ i ∈ S, f i)) := by
  have htr : ∀ i ∈ S, (f i).trace = 1 := fun i hi => (hf i hi).2
  have hpsd : ∀ i ∈ S, (f i).PosSemidef := fun i hi => (hf i hi).1
  refine ⟨?_, trace_of_uniform_average S hS f htr⟩
  · -- positive semidefinite
    exact psd_of_family_sum S hS f hpsd
end P2MHole03_484d9156

/-- Step 3: the uniform mixture of a finite nonempty family of density operators is a density
operator (PSD part: sum of PSD matrices times a positive scalar; trace part: `|S| · |S|⁻¹ = 1`). -/
lemma mixture_density {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M]
    (S : Finset ι) (hS : 0 < S.card) (f : ι → Matrix M M ℂ)
    (hf : ∀ i ∈ S, WildeQIT.IsDensityOperator (f i)) :
    WildeQIT.IsDensityOperator (((S.card : ℂ)⁻¹) • (∑ i ∈ S, f i)) := by
  (first | exact P2MHole03_484d9156.solution S hS f hf | (apply P2MHole03_484d9156.solution <;> assumption))

namespace P2MHole04_392a1c5b
theorem solution (c : ℂ) {n j : ℕ} (A : Matrix (Regs n (j + (1 : ℕ))) (Regs n (j + (1 : ℕ))) ℂ) :
    traceLast (c • A) = c • traceLast A := by
  ext a b
  simp only [traceLast, Matrix.of_apply, Matrix.smul_apply]
  calc
    _ = ∑ r : Fin (2 ^ n), c • A (Fin.snoc a r) (Fin.snoc b r) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Matrix.smul_apply c A (Fin.snoc a r) (Fin.snoc b r)).symm
    _ = c • ∑ r : Fin (2 ^ n), A (Fin.snoc a r) (Fin.snoc b r) := by
      exact (Finset.smul_sum).symm
end P2MHole04_392a1c5b

/-- Step 4: `traceLast` (partial trace over the last register) is linear: scalar part. -/
lemma traceLast_smul (c : ℂ) {n j : ℕ} (A : Matrix (Regs n (j + 1)) (Regs n (j + 1)) ℂ) :
    traceLast (c • A) = c • traceLast A := by
  (first | exact P2MHole04_392a1c5b.solution c A | (apply P2MHole04_392a1c5b.solution <;> assumption))

namespace P2MHole05_30b6f5b3
theorem solution {n j : ℕ} {ι : Type} [inst : DecidableEq ι] (S : Finset ι)
  (f : ι → Matrix (Regs n (j + (1 : ℕ))) (Regs n (j + (1 : ℕ))) ℂ) :
  traceLast (∑ i ∈ S, f i) = ∑ i ∈ S, traceLast (f i) := by
  apply Matrix.ext
  intro a b
  have h : (∑ x : Fin (2 ^ n), ∑ i ∈ S, f i (Fin.snoc a x) (Fin.snoc b x)) =
      ∑ i ∈ S, ∑ x : Fin (2 ^ n), f i (Fin.snoc a x) (Fin.snoc b x) := by
    exact Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 ^ n)))) (t := S)
  simp only [traceLast, Matrix.of_apply, Matrix.sum_apply]
  exact h
end P2MHole05_30b6f5b3

/-- Step 5: `traceLast` is linear: sum part. -/
lemma traceLast_sum {n j : ℕ} {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → Matrix (Regs n (j + 1)) (Regs n (j + 1)) ℂ) :
    traceLast (∑ i ∈ S, f i) = ∑ i ∈ S, traceLast (f i) := by
  (first | exact P2MHole05_30b6f5b3.solution S f | (apply P2MHole05_30b6f5b3.solution <;> assumption))

namespace P2MHole06_e608fde0
theorem solution {ι : Type} [inst : DecidableEq ι] {M : Type} [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  (S : Finset ι) (a : ι) (ha : a ∈ S) (f : ι → Matrix M M ℂ) (hf : ∀ i ∈ S, (f i).PosSemidef) (α w : ℝ)
  (hw : (0 : ℝ) ≤ w) (hαw : α ≤ w) : (↑w • ∑ i ∈ S, f i - ↑α • f a).PosSemidef := by
  have hsplit : ∑ i ∈ S, f i = f a + ∑ i ∈ S.erase a, f i := by
    exact Eq.symm (Finset.add_sum_erase S f ha)
  have hrest : (∑ i ∈ S.erase a, f i).PosSemidef :=
    Matrix.posSemidef_sum (S.erase a) fun i hi => hf i (Finset.mem_erase.mp hi).2
  have hgoal_eq : ↑w • ∑ i ∈ S, f i - ↑α • f a = w • f a - α • f a + w • (∑ i ∈ S.erase a, f i) := by
    calc
      _ = ↑w • (f a + ∑ i ∈ S.erase a, f i) - ↑α • f a := by
          rw [← hsplit]
      _ = ↑w • f a + ↑w • (∑ i ∈ S.erase a, f i) - ↑α • f a := by
          simp only [smul_add]
      _ = w • f a - α • f a + w • (∑ i ∈ S.erase a, f i) := by
          abel
  rw [hgoal_eq]
  apply Matrix.PosSemidef.add
  · rw [← sub_smul]
    exact Matrix.PosSemidef.smul (hf a ha) (sub_nonneg.mpr hαw)
  · exact Matrix.PosSemidef.smul hrest hw
end P2MHole06_e608fde0

/-- Step 6: a uniform mixture dominates each of its PSD members.
If every `f i` (`i ∈ S`) is PSD and `0 ≤ α ≤ w`, then `w • ∑_{i∈S} f i − α • f a` is PSD for any
`a ∈ S` (split the sum at `a`: `(w − α) • f a` plus `w` times the remaining PSD sum). -/
-- riskiest
lemma mixture_dominates_member {ι : Type} [DecidableEq ι] {M : Type} [Fintype M] [DecidableEq M]
    (S : Finset ι) (a : ι) (ha : a ∈ S) (f : ι → Matrix M M ℂ)
    (hf : ∀ i ∈ S, (f i).PosSemidef) (α w : ℝ) (hw : 0 ≤ w) (hαw : α ≤ w) :
    ((w : ℂ) • (∑ i ∈ S, f i) - ((α : ℂ) • f a)).PosSemidef := by
  (first | exact P2MHole06_e608fde0.solution S a ha f hf α w hw hαw | (apply P2MHole06_e608fde0.solution <;> assumption))

namespace P2MHole07_db1ead8d
theorem solution (s : ℕ) : (2 : ℕ) ^ (s + (1 : ℕ)) - (1 : ℕ) ≤ (2 : ℕ) ^ ((2 : ℕ) * s) := by
  cases s with
  | zero =>
    norm_num
  | succ n =>
    have h1 : (2 : ℕ) ^ (n + 1 + 1) - 1 ≤ (2 : ℕ) ^ (n + 1 + 1) := Nat.sub_le _ _
    have h2 : (2 : ℕ) ^ (n + 1 + 1) ≤ (2 : ℕ) ^ (2 * (n + 1)) := by
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 h2
end P2MHole07_db1ead8d

/-- Step 7: the mixing weight bound, `2^{2s} ≥ 2^{s+1} − 1`, so `2^{−2s} ≤ 1/(2^{s+1} − 1)`
and `c = 2` works uniformly in `s` (equality at `s = 0`). -/
lemma pow_two_bound (s : ℕ) : 2 ^ (s + 1) - 1 ≤ 2 ^ (2 * s) := by
  (first | exact P2MHole07_db1ead8d.solution s | (apply P2MHole07_db1ead8d.solution <;> assumption))

/-- **Domination by the reference state (Eq. (58) via Lemma 3.6, for every source model).**
There is a constant `c` such that for every source model `gen` and all `n, s, t`, the reference
family `μ = refState gen n s t` (the uniform mixture of the sources of all programs of length at
most `s`) is a quantum source (each `μ_{R₁…R_m}` is a density operator, consistent under tracing
out the last register), and for every program `T` with `|T| ≤ s` and every `m`,
`μ_{R₁…R_m} ≥ 2^{−cs} ρ^T_{R₁…R_m}`.

arXiv:2609.36912 (PDF of 2026-11-02), §4.2, Eq. (58), p.20, from Lemma 3.6, Eq. (41), p.17; the
consistency of the reference across `m` is the remark after Eq. (40), p.16.

**Formalization Note.** `A ≥ B` is `(A − B).PosSemidef` (p.15). The constant `c` is a natural
number, quantified before the source model, so it does not depend on `gen`, `n`, `t`, `s` or `m`.
The bound is stated for the reference family of this development (programs of length `≤ s` run in
the source model) instead of the paper's `μ^{U,p(s,t)}` (programs of length `p(s,t)` run on a
universal machine). -/
theorem solution :
    ∃ c : ℕ, ∀ (gen : SourceModel) (n s t : ℕ),
      (∀ m, WildeQIT.IsDensityOperator (refState gen n s t m)) ∧
      (∀ m, traceLast (refState gen n s t (m + 1)) = refState gen n s t m) ∧
      (∀ T : List Bool, T.length ≤ s → ∀ m,
        (refState gen n s t m - ((2 : ℂ) ^ (c * s))⁻¹ • (gen n t T).state m).PosSemidef) := by
  use 2
  intro gen n s t
  refine ⟨?_, ?_, ?_⟩
  · -- (1) each `refState gen n s t m` is a density operator
    intro m
    simpa [refState] using
      mixture_density (programs s) (programs_nonempty s) (fun T => (gen n t T).state m)
        (fun T _ => (gen n t T).density m)
  · -- (2) `traceLast (refState (m+1)) = refState m`
    intro m
    rw [refState, traceLast_smul, traceLast_sum (programs s) (fun T => (gen n t T).state (m + 1))]
    rw [Finset.sum_congr rfl (fun T _ => (gen n t T).consistent m)]
    simp [refState]
  · -- (3) `refState m ≥ 2^{−2s} · ρ^T_m` for every `|T| ≤ s`
    intro T hT m
    have ha : T ∈ programs s := by
      simp only [programs, Finset.mem_biUnion]
      refine ⟨T.length, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · exact Finset.mem_image.mpr ⟨T.get, Finset.mem_univ _, List.ofFn_get T⟩
    have hcard : (programs s).card ≤ 2 ^ (2 * s) := by
      rw [programs_card]
      exact pow_two_bound s
    have hpos : (0 : ℝ) < (programs s).card :=
      Nat.cast_pos.mpr (programs_nonempty s)
    have hcardR : (programs s).card ≤ (2 : ℝ) ^ (2 * s) := by
      simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcard
    have hαw : ((2 : ℝ) ^ (2 * s))⁻¹ ≤ ((programs s).card : ℝ)⁻¹ :=
      inv_anti₀ hpos hcardR
    have hw : 0 ≤ ((programs s).card : ℝ)⁻¹ :=
      le_of_lt (inv_pos.mpr hpos)
    simpa [refState, Complex.ofReal_inv, Complex.ofReal_pow] using
      mixture_dominates_member (programs s) T ha (fun U => (gen n t U).state m)
        (fun U _ => ((gen n t U).density m).1)
        ((2 : ℝ) ^ (2 * s))⁻¹ ((programs s).card : ℝ)⁻¹
        hw
        hαw
