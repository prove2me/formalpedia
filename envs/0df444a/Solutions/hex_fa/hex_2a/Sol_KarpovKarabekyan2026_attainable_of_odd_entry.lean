-- Prove2me | solution 1 for KarpovKarabekyan2026.attainable_of_odd_entry
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T11:38:34.751398+00:00
-- url     : https://prove2.me/submissions/d0e5cc9b-3b64-4a00-a40c-02b98eb2f898

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Theorems.hex_a9.hex_1c.Thm_KarpovKarabekyan2026_attainable_append
import Theorems.hex_ac.hex_60.Thm_KarpovKarabekyan2026_attainable_add_two_mul
import Mathlib

set_option autoImplicit false

open Finset

namespace KK26OddAux

open KarpovKarabekyan2026

/-- Computing a pattern once the score function is known explicitly. -/
theorem pattern_eq_of_scores {n m : ℕ} (P : Profile n m) (S : Fin m → ℕ)
    (hS : ∀ z, bordaScore P z = S z) (vs : List ℕ) (hnd : vs.Nodup) (hs : vs.Pairwise (· ≤ ·))
    (himg : univ.image S = vs.toFinset) :
    pattern P = vs.map (fun s => (univ.filter (fun z => S z = s)).card) := by
  have h : bordaScore P = S := funext hS
  unfold pattern
  rw [h, himg, (List.toFinset_sort _ hnd).2 hs]

/-- Prefix sums: `Σ_{i < k} m i`, written as in `finSigmaFinEquiv_apply`. -/
lemma prefix_eq {T : ℕ} (m : Fin T → ℕ) (k : Fin T) :
    ∑ i : Fin k.val, m (Fin.castLE k.2.le i) = ∑ i ∈ univ.filter (fun i : Fin T => i < k), m i := by
  let e : Fin k.val ↪ Fin T := ⟨Fin.castLE k.2.le, Fin.castLE_injective _⟩
  have : univ.filter (fun i : Fin T => i < k) = univ.map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [this, Finset.sum_map]
  rfl

/-- For `k < k'`, the prefix sum up to `k'` contains the prefix up to `k` and the level `k`. -/
lemma prefix_add_le {T : ℕ} (m : Fin T → ℕ) {k k' : Fin T} (hk : k < k') :
    ∑ i ∈ univ.filter (fun i : Fin T => i < k), m i + m k ≤
      ∑ i ∈ univ.filter (fun i : Fin T => i < k'), m i := by
  have hnot : k ∉ univ.filter (fun i : Fin T => i < k) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with rfl | hi
  · exact hk
  · exact hi.trans hk

/-- Voter 2 (0-indexed positions) on `2h+1` alternatives, indexed by combined weight `w`. -/
def va (h w : ℕ) : ℕ := if w ≤ h then 2 * w else 2 * (w - h) - 1

/-- Voter 3 (0-indexed positions). -/
def vb (h w : ℕ) : ℕ := if w ≤ h then h - w else 3 * h + 1 - w

lemma va_lt {h w : ℕ} (hw : w < 2 * h + 1) : va h w < 2 * h + 1 := by
  unfold va; split_ifs <;> omega

lemma vb_lt {h w : ℕ} (hw : w < 2 * h + 1) : vb h w < 2 * h + 1 := by
  unfold vb; split_ifs <;> omega

lemma va_inj {h w w' : ℕ} (_hw : w < 2 * h + 1) (_hw' : w' < 2 * h + 1)
    (heq : va h w = va h w') : w = w' := by
  unfold va at heq; split_ifs at heq <;> omega

lemma vb_inj {h w w' : ℕ} (_hw : w < 2 * h + 1) (_hw' : w' < 2 * h + 1)
    (heq : vb h w = vb h w') : w = w' := by
  unfold vb at heq; split_ifs at heq <;> omega

lemma va_add_vb {h w : ℕ} (hw : w < 2 * h + 1) : va h w + vb h w = w + h := by
  unfold va vb; split_ifs <;> omega

/-- A permutation of `Fin N` from an injective self-map of `[0, N)`. -/
noncomputable def permOf (N : ℕ) (f : ℕ → ℕ) (hlt : ∀ w, w < N → f w < N)
    (hinj : ∀ w w', w < N → w' < N → f w = f w' → w = w') : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun w => ⟨f w, hlt w w.2⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    exact Fin.ext (hinj _ _ x.2 y.2 (congrArg Fin.val hxy)))

lemma permOf_val (N : ℕ) (f : ℕ → ℕ) (hlt : ∀ w, w < N → f w < N)
    (hinj : ∀ w w', w < N → w' < N → f w = f w' → w = w') (z : Fin N) :
    (permOf N f hlt hinj z : ℕ) = f z := rfl

/-- Kelly and Qi's three-voter construction for an odd number of alternatives: every
sequence of positive level sizes with odd sum is a three-voter pattern. -/
theorem exists_profile_three_of_odd {T : ℕ} (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k)
    (hodd : Odd (∑ k, m k)) : ∃ P : Profile 3 (∑ k, m k), pattern P = List.ofFn m := by
  classical
  set N := ∑ k, m k with hNdef
  obtain ⟨h, hN⟩ := hodd
  let e : ((k : Fin T) × Fin (m k)) ≃ Fin N := finSigmaFinEquiv
  let M : Fin T → ℕ := fun k => ∑ i ∈ univ.filter (fun i : Fin T => i < k), m i
  have he : ∀ x : (k : Fin T) × Fin (m k), (e x : ℕ) = M x.1 + x.2 := by
    intro x
    show ((finSigmaFinEquiv x : Fin (∑ k, m k)) : ℕ) = _
    rw [finSigmaFinEquiv_apply, prefix_eq]
  -- the three ballots
  let π1 : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans e)
  let A : Equiv.Perm (Fin N) := permOf N (va h) (fun w hw => by rw [hN] at hw ⊢; exact va_lt hw)
    (fun w w' hw hw' heq => by rw [hN] at hw hw'; exact va_inj hw hw' heq)
  let B : Equiv.Perm (Fin N) := permOf N (vb h) (fun w hw => by rw [hN] at hw ⊢; exact vb_lt hw)
    (fun w w' hw hw' heq => by rw [hN] at hw hw'; exact vb_inj hw hw' heq)
  let P : Profile 3 N := ![π1, A, B]
  let F : Fin T → ℕ := fun k => 2 * M k + m k + h + 2
  have hscore : ∀ z, bordaScore P z = F (e.symm z).1 := by
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [Equiv.symm_apply_apply]
    have hx : (x.2 : ℕ) < m x.1 := x.2.2
    have hz : (e x : ℕ) < 2 * h + 1 := by rw [← hN]; exact (e x).2
    have h1 : (π1 (e x) : ℕ) = M x.1 + (m x.1 - (x.2 + 1)) := by
      simp only [π1, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      rw [he]
      simp
    have h23 : (A (e x) : ℕ) + (B (e x) : ℕ) = (e x : ℕ) + h := by
      simp only [A, B, permOf_val]
      exact va_add_vb hz
    simp only [bordaScore, Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [h1]
    rw [he] at h23
    simp only [F]
    omega
  have hmono : StrictMono F := by
    intro k k' hk
    have := prefix_add_le m hk
    have := hpos k'
    simp only [F, M]
    omega
  refine ⟨P, ?_⟩
  rw [pattern_eq_of_scores P (fun z => F (e.symm z).1) hscore (List.ofFn F)
    (List.nodup_ofFn.2 hmono.injective) (List.pairwise_ofFn.2 fun i j hij => (hmono hij).le) ?_]
  · rw [List.map_ofFn]
    congr 1
    funext k
    simp only [Function.comp_apply, hmono.injective.eq_iff]
    rw [Finset.card_filter,
      Fintype.sum_equiv e.symm _ (fun x => if x.1 = k then 1 else 0) (fun z => rfl),
      Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · ext s
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e ⟨k, ⟨0, hpos k⟩⟩, by rw [Equiv.symm_apply_apply]⟩

/-- Every list of positive integers with odd sum is attainable with three voters. -/
theorem attainable_three_of_odd_sum (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hodd : Odd L.sum) :
    Attainable 3 L := by
  have hL : List.ofFn (fun k : Fin L.length => L[k]) = L := List.ofFn_getElem
  have hs : ∑ k : Fin L.length, L[k] = L.sum := Fin.sum_univ_getElem L
  obtain ⟨P, hP⟩ := exists_profile_three_of_odd (fun k : Fin L.length => L[k])
    (fun k => hpos _ (List.getElem_mem _)) (hs ▸ hodd)
  show ∃ P : Profile 3 L.sum, pattern P = L
  rw [← hs]
  exact ⟨P, hP.trans hL⟩

end KK26OddAux

open KarpovKarabekyan2026 KK26OddAux in
theorem solution (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) (L : List ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hm : 2 ≤ L.sum) (hodd : ∃ x ∈ L, Odd x) : Attainable n L := by
  -- it suffices to treat three voters (Principle 2)
  suffices h3 : Attainable 3 L by
    obtain ⟨k, rfl⟩ := hn
    have := attainable_add_two_mul h3 (k - 1)
    rwa [show 3 + 2 * (k - 1) = 2 * k + 1 by omega] at this
  by_cases hL : Odd L.sum
  · exact attainable_three_of_odd_sum L hpos hL
  · -- even total: split at an odd entry into two blocks of odd sum (Principle 3)
    obtain ⟨x, hxL, hx⟩ := hodd
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hxL
    have hev : Even (s.sum + x + t.sum) := by
      rw [Nat.not_odd_iff_even] at hL
      simpa [List.sum_append, add_assoc] using hL
    have hps : ∀ y ∈ s, 0 < y := fun y hy => hpos y (List.mem_append_left _ hy)
    have hpt : ∀ y ∈ t, 0 < y := fun y hy => hpos y (by simp [hy])
    have hpx : 0 < x := hpos x (by simp)
    by_cases hs : Odd s.sum
    · have h1 := attainable_three_of_odd_sum s hps hs
      have h2 : Attainable 3 (x :: t) := by
        refine attainable_three_of_odd_sum (x :: t) ?_ ?_
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hpx
          · exact hpt y hy
        · rw [List.sum_cons]
          rcases hs with ⟨a, ha⟩
          rcases hev with ⟨b, hb⟩
          exact ⟨b - a - 1, by omega⟩
      exact attainable_append (by norm_num) h1 h2
    · rw [Nat.not_odd_iff_even] at hs
      have h1 : Attainable 3 (s ++ [x]) := by
        refine attainable_three_of_odd_sum (s ++ [x]) ?_ ?_
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hps y hy
          · rw [List.mem_singleton.1 hy]; exact hpx
        · rw [List.sum_append, List.sum_singleton]
          exact hs.add_odd hx
      have h2 : Attainable 3 t := by
        refine attainable_three_of_odd_sum t hpt ?_
        rcases hs with ⟨a, ha⟩
        rcases hx with ⟨c, hc⟩
        rcases hev with ⟨b, hb⟩
        exact ⟨b - a - c - 1, by omega⟩
      have := attainable_append (by norm_num) h1 h2
      simpa using this
