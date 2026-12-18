-- Prove2me | solution 1 for WernerNondistill.proposition_8_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:41:14.998698+00:00
-- url     : https://prove2.me/submissions/e70cbfd4-8a44-496b-927b-d730ec52cf65

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

open Matrix

open WernerNondistill

namespace P82aux

section general

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Take the copies in `J` from `a` and the others from `b`. -/
def mix (J : Finset κ) (a b : ∀ i, ι i) : ∀ i, ι i := fun i => if i ∈ J then a i else b i

lemma merge_mix (J : Finset κ) (z z' : ∀ i : {i // i ∈ J}, ι i) (x y : ∀ i : {i // i ∉ J}, ι i) :
    mix J (merge J z x) (merge J z' y) = merge J z y := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma merge_symm (J : Finset κ) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    merge J z x = (Equiv.piEquivPiSubtypeProd (· ∈ J) ι).symm (z, x) := rfl

/-- The squared Hilbert–Schmidt norm of a partial trace as a sum over pairs of configurations. -/
lemma frobSq_ptrace (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) := by
  have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ J) ι with he
  set G : (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∈ J}, ι i) →
      (∀ i : {i // i ∈ J}, ι i) → ℂ :=
    fun x y z z' => C (merge J z x) (merge J z y) * star (C (merge J z' x) (merge J z' y)) with hG
  have hL : ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' := by
    unfold frobSq ptraceJ
    simp only [Complex.ofReal_sum, hn, Matrix.of_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
      hG]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hR : ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) =
      ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← merge_symm, ← merge_symm, merge_mix, merge_mix]
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' = ∑ x, ∑ z, ∑ y, ∑ z', G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ z', ∑ y, G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := Finset.sum_comm

end general

section blocks

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {m : ℕ}

/-- Subsets of copies are tuples of subsets of the blocks. -/
def E1 (blk : Fin k → Fin m) : Finset (Fin k) ≃ (∀ r : Fin m, Finset {i // blk i = r}) where
  toFun J := fun r => J.subtype (fun i => blk i = r)
  invFun F := Finset.univ.filter (fun i => (⟨i, rfl⟩ : {j // blk j = blk i}) ∈ F (blk i))
  left_inv J := by
    ext i
    simp [Finset.mem_subtype]
  right_inv F := by
    funext r
    ext ⟨i, hi⟩
    subst hi
    simp [Finset.mem_subtype]

/-- Configurations of all copies are tuples of block configurations. -/
def E2 (blk : Fin k → Fin m) : (∀ i, ι i) ≃ (∀ r : Fin m, ∀ i : {i // blk i = r}, ι i.val) where
  toFun a := fun r i => a i.val
  invFun g := fun i => g (blk i) ⟨i, rfl⟩
  left_inv a := rfl
  right_inv g := by
    funext r i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma card_fiber (blk : Fin k → Fin m) (J : Finset (Fin k)) :
    J.card = ∑ r, (J.subtype (fun i => blk i = r)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_subtype]

lemma mix_restrict (blk : Fin k → Fin m) (J : Finset (Fin k)) (a b : ∀ i, ι i) (r : Fin m) :
    (fun i : {i // blk i = r} => mix J a b i.val) =
      mix (J.subtype (fun i => blk i = r)) (fun i => a i.val) (fun i => b i.val) := by
  funext i
  simp [mix, Finset.mem_subtype]

end blocks

end P82aux

open P82aux in
/-- **Proposition 8.2** (exact block factorization). For a block map `blk : [k] → [m]` and block
factors `C_{Br}`, `q_k(α, C_{B1} ⊗ ⋯ ⊗ C_{Bm}) = ∏_r q_{|Br|}(α, C_{Br})` for every real `α`. -/
theorem solution (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (m : ℕ) (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (α : ℝ) :
    qForm α (blockTensor blk Cb) = ∏ r : Fin m, qForm α (Cb r) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  have hL : ((qForm α (blockTensor blk Cb) : ℝ) : ℂ) = ∑ J : Finset (Fin k), (α : ℂ) ^ J.card *
      ∑ a, ∑ b, blockTensor blk Cb a (mix J a b) * star (blockTensor blk Cb (mix J b a) b) := by
    unfold qForm
    push_cast
    simp only [frobSq_ptrace]
  have hR : ∀ r, ((qForm α (Cb r) : ℝ) : ℂ) = ∑ Jr : Finset {i // blk i = r}, (α : ℂ) ^ Jr.card *
      ∑ ar, ∑ br, Cb r ar (mix Jr ar br) * star (Cb r (mix Jr br ar) br) := by
    intro r
    unfold qForm
    push_cast
    simp only [frobSq_ptrace]
  rw [hL]
  simp only [hR]
  rw [Fintype.prod_sum]
  rw [← Fintype.sum_equiv (E1 blk) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_pow_eq_pow_sum, card_fiber blk J]
    rfl
  · rw [Fintype.prod_sum]
    rw [← Fintype.sum_equiv (E2 blk) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_sum]
    rw [← Fintype.sum_equiv (E2 blk) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [blockTensor, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 := mix_restrict blk J a b r
    have h2 := mix_restrict blk J b a r
    simp only [E2, E1, Equiv.coe_fn_mk]
    rw [h1, h2]
