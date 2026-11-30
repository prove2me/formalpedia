-- Prove2me | solution 1 for IDPDilation.primal_treedepth_periodic_convexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:36.792216+00:00
-- url     : https://prove2.me/submissions/7ba26cd0-5b5b-4fa6-8617-98038bda99f9

import Theorems.hex_b7.hex_10.Thm_IDPDilation_lemma_17
import Theorems.hex_6d.hex_de.Thm_IDPDilation_corollary_15
import Theorems.hex_33.hex_9d.Thm_IDPDilation_klein_reuter_graver_bound
import Theorems.hex_2c.hex_3a.Thm_IDPDilation_prop11_primal_treedepth

namespace IDPDilation.PTPCAux
open FourBlockIP.FPT IDPDilation

theorem invert_td {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j0 : Fin n) {d : ℕ} {S : Finset (Fin n)}
    (h : DualTDLe A.transpose d S) : DualTDLe (invertColumn A j0).transpose d S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    refine DualTDLe.split _ S T hd hS hT ?_ ih1 ih2
    intro i hi i' hi' j
    simp only [Matrix.transpose_apply, invertColumn]
    rcases hsep i hi i' hi' j with h | h <;> simp only [Matrix.transpose_apply] at h <;>
      [left; right] <;> split_ifs <;> simp [h]
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

theorem td_succ {ρ τ : Type} [DecidableEq ρ] (B : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe B d S) : DualTDLe B (d + 1) S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 => exact DualTDLe.split _ S T hd hS hT hsep ih1 ih2
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

/-- Pull back along a row embedding, when non-adjacency of the images implies non-adjacency. -/
theorem td_pull {ρ ρ' τ τ' : Type} [Fintype ρ] [DecidableEq ρ] [DecidableEq ρ']
    (A : Matrix ρ' τ' ℤ) (B : Matrix ρ τ ℤ) (c : ρ ↪ ρ')
    (H : ∀ i i', (∀ j', A (c i) j' = 0 ∨ A (c i') j' = 0) → ∀ j, B i j = 0 ∨ B i' j = 0)
    {d : ℕ} {S : Finset ρ'} (h : DualTDLe A d S) :
    DualTDLe B d (Finset.univ.filter (fun i => c i ∈ S)) := by
  induction h with
  | empty d => simpa using DualTDLe.empty (A := B) d
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    have he : Finset.univ.filter (fun i => c i ∈ S ∪ T) =
        Finset.univ.filter (fun i => c i ∈ S) ∪ Finset.univ.filter (fun i => c i ∈ T) := by
      ext x; simp
    rw [he]
    rcases (Finset.univ.filter (fun i => c i ∈ S)).eq_empty_or_nonempty with h1 | h1
    · rw [h1, Finset.empty_union]; exact ih2
    rcases (Finset.univ.filter (fun i => c i ∈ T)).eq_empty_or_nonempty with h2 | h2
    · rw [h2, Finset.union_empty]; exact ih1
    refine DualTDLe.split _ _ _ ?_ h1 h2 ?_ ih1 ih2
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      exact Finset.disjoint_left.1 hd hx hx'
    · intro i hi i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact H i i' (fun j' => hsep _ hi _ hi' j')
  | remove d S i hi _ ih =>
    by_cases hx : ∃ a, c a = i
    · obtain ⟨a, rfl⟩ := hx
      have he : Finset.univ.filter (fun x => c x ∈ insert (c a) S) =
          insert a (Finset.univ.filter (fun x => c x ∈ S)) := by
        ext x; simp [c.injective.eq_iff]
      rw [he]
      exact DualTDLe.remove _ _ _ (by simpa using hi) ih
    · have he : Finset.univ.filter (fun x => c x ∈ insert i S) =
          Finset.univ.filter (fun x => c x ∈ S) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact absurd ⟨x, h⟩ hx
          · exact h
        · exact Or.inr
      rw [he]
      exact td_succ _ ih

end IDPDilation.PTPCAux

open FourBlockIP.FPT IDPDilation Matrix in
theorem solution (d e Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A.transpose e Finset.univ → ∀ (r : Fin (d + m') → ℤ) (f : SepConvexExt n),
        ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r M
          (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by
  obtain ⟨N, hN0, hidp⟩ := IDPDilation.corollary_15 e Δ
  obtain ⟨U, hU⟩ := IDPDilation.klein_reuter_graver_bound (e + 1) (max Δ 1)
  let G : ℕ := U
  let ℓ : ℕ := (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d
  have hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ := (Nat.lt_two_pow_self).le
  refine ⟨2 ^ ℓ * N, by positivity, fun {m' n} A hA htd r f => ?_⟩
  let cls : MatrixClass := {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2.transpose e Finset.univ}
  have hcls : ClosedUnderInvertingColumns cls := by
    intro m'' n'' A'' hA'' j
    obtain ⟨hb, ht⟩ := hA''
    refine ⟨fun a c => ?_, IDPDilation.PTPCAux.invert_td A'' j ht⟩
    simp only [invertColumn]
    split_ifs
    · rw [abs_neg]; exact hb a c
    · exact hb a c
  have hmem : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls := ⟨hA, htd⟩
  set A' : Matrix (Fin d ⊕ Fin m') (Fin n ⊕ Fin d) ℤ := Matrix.fromCols (A.submatrix finSumFinEquiv id)
    (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) with hA'def
  have hA'b : ∀ i j, |A' i j| ≤ ((max Δ 1 : ℕ) : ℤ) := by
    intro i j
    rcases j with j | k
    · simp only [A', Matrix.fromCols_apply_inl, Matrix.submatrix_apply, id]
      exact (hA _ _).trans (by exact_mod_cast le_max_left Δ 1)
    · rcases i with a | b
      · simp only [A', Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.one_apply]
        split_ifs <;> simp
      · simp [A']
  -- column embedding of A' into augment A
  let cf : Fin n ⊕ Fin d → Fin (n + (d + m')) :=
    Sum.elim (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + (d + m'))))
      (fun k : Fin d => (⟨n + k.val, by omega⟩ : Fin (n + (d + m'))))
  have cinj : Function.Injective cf := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [cf, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hxy <;>
      first | (congr 1; ext; omega) | (exfalso; omega)
  let c : Fin n ⊕ Fin d ↪ Fin (n + (d + m')) := ⟨cf, cinj⟩
  have hkey : ∀ s x, A' s x = augment A (finSumFinEquiv s) (cf x) := by
    intro s x
    rcases x with j | k
    · show A (finSumFinEquiv s) j = augment A (finSumFinEquiv s) ⟨j.val, by omega⟩
      unfold augment
      rw [dif_pos j.isLt]
    · show Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ) s k =
        augment A (finSumFinEquiv s) ⟨n + k.val, by omega⟩
      unfold augment
      rw [dif_neg (by simp)]
      simp only [add_tsub_cancel_left]
      have hk := k.isLt
      by_cases h' : k.val = (finSumFinEquiv s).val
      · rw [if_pos h']
        rcases s with a | b
        · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at h'
          have : a = k := Fin.ext h'.symm
          subst this
          simp
        · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h'
          omega
      · rw [if_neg h']
        rcases s with a | b
        · have : a ≠ k := fun h => h' (by subst h; simp)
          simp [this]
        · simp
  have htd' : DualTDLe A'.transpose (e + 1) Finset.univ := by
    have h1 := (IDPDilation.prop11_primal_treedepth A e htd).2
    have := IDPDilation.PTPCAux.td_pull (augment A).transpose A'.transpose c ?_ h1
    · simpa using this
    · intro i i' hii s
      have := hii (finSumFinEquiv s)
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hkey, hkey]
      exact this
  have hG : ∀ y : Fin n ⊕ Fin d → ℤ, A' *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, A' *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y :=
    fun y hy => hU A' hA'b htd' y hy
  exact IDPDilation.lemma_17 cls N hN0 hidp hcls A hmem G hG ℓ hℓ r f
