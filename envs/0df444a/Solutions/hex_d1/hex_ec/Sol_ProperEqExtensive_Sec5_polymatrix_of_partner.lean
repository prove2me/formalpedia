-- Prove2me | solution 1 for ProperEqExtensive.Sec5.polymatrix_of_partner
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:59.196134+00:00
-- url     : https://prove2.me/submissions/dcd9e3ef-06c4-408c-a706-47f3ce148c18

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Classical

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

lemma list_partner {n : ℕ} {T : Fin n → TFDP} (i : Fin n) (E : Finset (Fin n))
    (l : List (EFGTerm n T)) (q : EFGTerm n T → Fin n) (hq : ∀ t ∈ l, q t ∈ E)
    (p : EFGTerm n T → ℝ) (a : Fin (T i).m → ℝ) (b : ∀ j, Fin (T j).m → ℝ) :
    ∑ j ∈ E, ∑ σ, ∑ τ,
      ((l.map (fun t => if q t = j ∧ t.seq i = σ ∧ t.seq j = τ then p t else 0)).sum) * a σ * b j τ =
      (l.map (fun t => p t * a (t.seq i) * b (q t) (t.seq (q t)))).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun s hs => hq s (List.mem_cons_of_mem _ hs))]
    congr 1
    have hqt : q t ∈ E := hq t List.mem_cons_self
    rw [Finset.sum_eq_single_of_mem (q t) hqt (fun j _ hj => Finset.sum_eq_zero (fun σ _ =>
      Finset.sum_eq_zero (fun τ _ => by simp [Ne.symm hj])))]
    rw [Fintype.sum_eq_single (t.seq i) (fun σ hσ => Finset.sum_eq_zero (fun τ _ => by
      simp [Ne.symm hσ]))]
    rw [Fintype.sum_eq_single (t.seq (q t)) (fun τ hτ => by simp [Ne.symm hτ])]
    simp

theorem polymatrix_of_partner' (Γ : EFG) (h2 : 2 ≤ Γ.n)
    (h : ∀ t ∈ Γ.terms, ∀ i, t.pay i ≠ 0 →
      ((Finset.univ.erase i).filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 1) :
    Γ.IsPolymatrix := by
  intro i
  have hj0 : ∃ j0 : Fin Γ.n, j0 ≠ i := by
    by_contra hc
    push_neg at hc
    have : Fintype.card (Fin Γ.n) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => (hc a).trans (hc b).symm)
    simp at this; omega
  obtain ⟨j0, hj0i⟩ := hj0
  let q : EFGTerm Γ.n Γ.T → Fin Γ.n := fun t =>
    if hx : ∃ k ∈ Finset.univ.erase i, t.seq k ≠ (Γ.T k).root then hx.choose else j0
  have hqE : ∀ t, q t ∈ Finset.univ.erase i := by
    intro t
    simp only [q]
    split_ifs with hx
    · exact hx.choose_spec.1
    · simp [hj0i]
  refine ⟨fun j σ τ => (Γ.terms.map (fun t =>
    if q t = j ∧ t.seq i = σ ∧ t.seq j = τ then (t.pay i : ℝ) else 0)).sum, fun x hx => ?_⟩
  show _ = ∑ j ∈ Finset.univ.erase i, ∑ σ, ∑ τ, (Γ.terms.map (fun t =>
    if q t = j ∧ t.seq i = σ ∧ t.seq j = τ then (t.pay i : ℝ) else 0)).sum * x i σ * x j τ
  rw [list_partner i _ Γ.terms q (fun t _ => hqE t) (fun t => (t.pay i : ℝ)) (x i) x]
  unfold EFG.U
  congr 1
  apply List.map_congr_left
  intro t ht
  by_cases hp : (t.pay i : ℝ) = 0
  · rw [hp]; ring
  have hp' : t.pay i ≠ 0 := by exact_mod_cast hp
  have hcard := h t ht i hp'
  have hqi : q t ≠ i := (Finset.mem_erase.1 (hqE t)).1
  -- every other player sits at its root sequence
  have hroot : ∀ k, k ≠ i → k ≠ q t → t.seq k = (Γ.T k).root := by
    intro k hki hkq
    by_contra hne
    have hx : ∃ k ∈ Finset.univ.erase i, t.seq k ≠ (Γ.T k).root :=
      ⟨k, Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩, hne⟩
    have hqdef : q t = hx.choose := by simp only [q, dif_pos hx]
    have hmem1 : k ∈ (Finset.univ.erase i).filter (fun k => t.seq k ≠ (Γ.T k).root) :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩, hne⟩
    have hmem2 : hx.choose ∈ (Finset.univ.erase i).filter (fun k => t.seq k ≠ (Γ.T k).root) :=
      Finset.mem_filter.2 hx.choose_spec
    have := Finset.card_le_one.1 hcard _ hmem1 _ hmem2
    exact hkq (this.trans hqdef.symm)
  have hprod : ∏ k, x k (t.seq k) = x i (t.seq i) * x (q t) (t.seq (q t)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hqi, Finset.mem_univ (q t)⟩)]
    have : ∏ k ∈ ((Finset.univ.erase i).erase (q t)), x k (t.seq k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hk1 := Finset.ne_of_mem_erase hk
      have hk2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [hroot k hk2 hk1]
      exact (hx k).1
    rw [this, mul_one]
  rw [hprod]
  ring

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution (Γ : EFG) (h2 : 2 ≤ Γ.n)
    (h : ∀ t ∈ Γ.terms, ∀ i, t.pay i ≠ 0 →
      ((Finset.univ.erase i).filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 1) :
    Γ.IsPolymatrix :=
  ProperEqExtensive.Sec5.polymatrix_of_partner' Γ h2 h
