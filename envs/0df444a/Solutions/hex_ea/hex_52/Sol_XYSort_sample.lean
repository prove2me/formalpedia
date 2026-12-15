-- Prove2me | solution 1 for XYSort.sample
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:39:46.397027+00:00
-- url     : https://prove2.me/submissions/27e80416-4beb-4241-8671-70c6c03008db

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_77.hex_ad.Def_XYSample
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace XYSort
open Finset
variable {V : Type} {d : ℕ} [NeZero d]

private theorem distSum {ι : Type} (s : Finset ι) (k : ℕ) (g : ι → ℕ) :
    k * ∑ i ∈ s, g i = ∑ i ∈ s, k * g i := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using (sum_nsmul s k g).symm

private def wt (M : Finset (V × V)) (x : V → Fin d) := 2 ^ (M.card - retained M x)

variable [Fintype V] [DecidableEq V]

omit [NeZero d] in
private theorem exchange (e : V × V) (he : e.1 ≠ e.2) (g : (V → Fin d) → ℕ) :
    d^2 * (∑ x, g x) = ∑ x : V → Fin d, ∑ y : Fin d × Fin d,
      g (Function.update (Function.update x e.1 y.1) e.2 y.2) := by
  let swap : ((V → Fin d) × (Fin d × Fin d)) → ((V → Fin d) × (Fin d × Fin d)) :=
    fun z => (Function.update (Function.update z.1 e.1 z.2.1) e.2 z.2.2, z.1 e.1, z.1 e.2)
  have inv : ∀ z, swap (swap z) = z := by
    rintro ⟨x,a,b⟩
    simp only [swap, Function.update_self, Function.update_of_ne he]
    rw [Function.update_comm he.symm]; simp
  have eq : (∑ z : (V → Fin d) × (Fin d × Fin d), g z.1) =
      ∑ z : (V → Fin d) × (Fin d × Fin d), g (swap z).1 := by
    exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun z _ => inv z) (fun z _ => inv z)
      (fun z _ => by rw [inv])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simpa only [swap, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    ← sq, distSum] using eq

private theorem moment (M : Finset (V × V)) (hM : IsMatching M) :
    (d^2)^M.card * (∑ x : V → Fin d, wt M x) =
    (2*d^2 - 1)^M.card * d^Fintype.card V := by
  induction M using Finset.induction_on with
  | empty => simp [wt]
  | @insert e M he ih =>
    have hne := hM.1 e (mem_insert_self _ _)
    have hm : IsMatching M := ⟨fun f hf => hM.1 f (mem_insert_of_mem hf),
      fun f hf g hg => hM.2 f (mem_insert_of_mem hf) g (mem_insert_of_mem hg)⟩
    have step : d^2 * (∑ x : V → Fin d, wt (insert e M) x) =
        (2*d^2 - 1) * (∑ x : V → Fin d, wt M x) := by
      rw [exchange e hne, distSum]
      apply sum_congr rfl
      intro x _
      let f := fun y : Fin d × Fin d => Function.update (Function.update x e.1 y.1) e.2 y.2
      have unchanged (y : Fin d × Fin d) : retained M (f y) = retained M x := by
        unfold retained
        congr 1
        apply filter_congr
        intro z hz
        obtain ⟨h1,h2,h3,h4⟩ := hM.2 z (mem_insert_of_mem hz) e (mem_insert_self _ _)
          (by rintro rfl; contradiction)
        simp [f, h1, h2, h3, h4]
      have one (y : Fin d × Fin d) :
          wt (insert e M) (f y) + (if y = (0,0) then wt M x else 0) = 2 * wt M x := by
        have h := unchanged y
        have hl : retained M x ≤ M.card := card_filter_le _ _
        have ce : f y e.1 = y.1 := by simp [f, hne]
        have ce' : f y e.2 = y.2 := by simp [f]
        unfold wt
        rw [card_insert_of_notMem he]
        unfold retained at h ⊢
        rw [filter_insert, ce, ce']; simp only [Prod.ext_iff]
        split
        · rw [card_insert_of_notMem (fun hh => he (mem_filter.mp hh).1), h,
            Nat.add_sub_add_right, two_mul]
        · unfold retained at hl; rw [h, Nat.add_comm M.card, Nat.add_sub_assoc hl, pow_add, pow_one, add_zero]
      have hs := sum_congr (s₁ := univ) rfl (fun y _ => one y)
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hs
      have hd : 0 < d := NeZero.pos d
      apply Nat.add_right_cancel (m := wt M x)
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2*d^2 by exact Nat.succ_le_of_lt (by positivity))]
      exact hs.trans (by ring)
    rw [card_insert_of_notMem he, pow_succ, Nat.mul_assoc, step,
      Nat.mul_left_comm, ih hm, pow_succ _ M.card]; ring

private theorem tail (M : Finset (V × V)) (hM : IsMatching M) (k : ℕ) :
    (2*d^2)^M.card * (univ.filter (fun x : V → Fin d => retained M x < k)).card ≤
    2^k * (2*d^2 - 1)^M.card * d^Fintype.card V := by
  let B := univ.filter (fun x : V → Fin d => retained M x < k)
  have h : 2^M.card * B.card ≤ 2^k * ∑ x : V → Fin d, wt M x := by
    calc
      _ = ∑ _x ∈ B, 2^M.card := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ B, 2^k * wt M x := by
        apply sum_le_sum
        intro x hx
        have := (mem_filter.mp hx).2
        unfold wt
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [← distSum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
  calc
    _ = (d^2)^M.card * (2^M.card * B.card) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left ((d^2)^M.card) h).trans
      rw [Nat.mul_left_comm, moment M hM, Nat.mul_assoc]

private def layer (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] (s : ℕ) :=
  univ.filter (fun x : V → Fin d => sampleSize x = s)

private lemma change (x : V → Fin d) (v : V) (h : x v ≠ 0) :
    sampleSize (Function.update x v 0) = sampleSize x + 1 := by
  unfold sampleSize
  have he : univ.filter (fun i => Function.update x v 0 i = 0) =
      insert v (univ.filter (fun i => x i = 0)) := by
    ext i
    by_cases hi : i = v <;> simp [hi]
  rw [he, card_insert_of_notMem (by simp [h])]

private theorem recurrence (s : ℕ) :
    (layer V d s).card * (Fintype.card V - s) =
    (layer V d (s+1)).card * ((s+1)*(d-1)) := by
  let L := fun x : V → Fin d => univ.filter (fun v => x v ≠ 0)
  let R := fun x : V → Fin d =>
    (univ.filter (fun v => x v = 0)) ×ˢ ((univ : Finset (Fin d)).erase 0)
  have eq : ((layer V d s).sigma L).card = ((layer V d (s+1)).sigma R).card := by
    refine card_bij' (fun z _ => ⟨Function.update z.1 z.2 0, z.2, z.1 z.2⟩)
      (fun z _ => ⟨Function.update z.1 z.2.1 z.2.2, z.2.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x,v⟩ hx
      simp [layer,L] at hx
      simp [layer,R,change x v hx.2,hx.1,hx.2]
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      have h := change (Function.update x v a) v (by simp [hx.2.2])
      rw [Function.update_idem, ← hx.2.1, Function.update_eq_self, hx.1] at h
      simp [layer,L,hx.2.2, (Nat.succ.inj h).symm]
    · rintro ⟨x,v⟩ hx
      simp
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      simp [← hx.2.1]
  rw [card_sigma, card_sigma] at eq
  refine Eq.trans (sum_const_nat (s := layer V d s) (f := fun x => (L x).card) ?_).symm
    (eq.trans (sum_const_nat ?_))
  · intro x hx
    have h := card_filter_add_card_filter_not (s := univ) (fun v => x v = 0)
    change sampleSize x + (L x).card = _ at h
    rw [(mem_filter.mp hx).2, card_univ] at h
    omega
  · intro x hx
    unfold R
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact congrArg (· * (d-1)) (mem_filter.mp hx).2

private theorem peak (hd : 2 ≤ d) (j : ℕ) :
    (layer V d j).card ≤ (layer V d ((Fintype.card V + 1)/d)).card := by
  let m := (Fintype.card V + 1)/d
  have step (s : ℕ) : s < m → (layer V d s).card ≤ (layer V d (s+1)).card := by
    intro h
    have he := (Nat.le_div_iff_mul_le (NeZero.pos d)).mp (show s+1 ≤ m from h)
    have hl : (s+1)*(d-1) ≤ Fintype.card V - s := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  have down (s : ℕ) : m ≤ s → (layer V d (s+1)).card ≤ (layer V d s).card := by
    intro h
    have he := (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mp (show m < s+1 by omega)
    have hl : Fintype.card V - s ≤ (s+1)*(d-1) := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  rcases le_total j m with hj|hj
  · induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (step i hi).trans ih
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi).trans ih

private theorem mode (hd : 2 ≤ d) :
    d^Fintype.card V ≤ (Fintype.card V+1) * (layer V d ((Fintype.card V+1)/d)).card := by
  have h : Set.MapsTo (sampleSize (V := V) (d := d)) ↑(univ : Finset (V → Fin d))
      ↑(range (Fintype.card V+1)) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have he := card_eq_sum_card_fiberwise h
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at he
  rw [he]
  apply (sum_le_sum (fun j (_ : j ∈ range (Fintype.card V+1)) => peak (V := V) hd j)).trans
  simp
theorem _root_.solution {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (m k : ℕ) (F : Finset (Finset (V × V))) (hF : ∀ M ∈ F, IsMatching M ∧ M.card = m) :
    let s := (Fintype.card V + 1) / d
    let Ω := Finset.univ.filter (fun x : V → Fin d => sampleSize x = s)
    0 < Ω.card ∧
    (2*d^2)^m * (failures d s k F).card ≤
      F.card * 2^k * (2*d^2 - 1)^m * (Fintype.card V + 1) * Ω.card := by
  classical
  intro s Ω
  have hm : d^Fintype.card V ≤ (Fintype.card V+1)*Ω.card := mode hd
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at hm
    exact (Nat.not_le_of_gt (Nat.pow_pos (NeZero.pos d))) hm
  let B := fun M : Finset (V × V) => univ.filter (fun x : V → Fin d => retained M x < k)
  have sub : failures d s k F ⊆ F.biUnion B := by
    intro x hx
    obtain ⟨M,hM,hxM⟩ := (mem_filter.mp hx).2.2
    exact mem_biUnion.mpr ⟨M,hM,mem_filter.mpr ⟨mem_univ _, hxM⟩⟩
  calc
    _ ≤ (2*d^2)^m * (∑ M ∈ F, (B M).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ M ∈ F, (2*d^2)^m * (B M).card := distSum _ _ _
    _ ≤ ∑ _M ∈ F, 2^k * (2*d^2 - 1)^m * ((Fintype.card V+1)*Ω.card) := by
      apply sum_le_sum
      intro M hM
      rw [← (hF M hM).2]
      exact (tail M (hF M hM).1 k).trans (Nat.mul_le_mul_left _ hm)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl)]; ring
end XYSort
