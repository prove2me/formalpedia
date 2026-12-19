-- Prove2me | solution 1 for AutobidInapprox.label_gadgets_restrict_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:03:18.902428+00:00
-- url     : https://prove2.me/submissions/1472bdb1-5995-4866-8524-f0878cf5e2b1

import Mathlib
import Theorems.hex_ce.hex_a1.Thm_AutobidInapprox_conservative_ext_approx
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

theorem lgr_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lgr_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lgr_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

end AutobidInapprox

open AutobidInapprox in
theorem solution (d : ℕ) {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (m : Fin d × L → ℝ)
    (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) (k : Fin d) :
    (labelGadget L η M K).IsApproxEquilibrium β (fun σ => m (k, σ))
      (fun σ j => x (k, σ) (k, j)) := by
  set G := labelGadget L η M K with hG
  set G' := labelGadgets d L η M K with hG'
  let eN : L ↪ Fin d × L := ⟨fun σ => (k, σ), fun a b hab => by simpa using hab⟩
  let eS : Option L ↪ Fin d × Option L := ⟨fun j => (k, j), fun a b hab => by simpa using hab⟩
  have heN : ∀ σ, eN σ = (k, σ) := fun _ => rfl
  have heS : ∀ j, eS j = (k, j) := fun _ => rfl
  have hval' : ∀ p q, G'.val p q = if p.1 = q.1 then G.val p.2 q.2 else 0 := fun _ _ => rfl
  have hbid' : ∀ p q, G'.bid m p q = m p * (if p.1 = q.1 then G.val p.2 q.2 else 0) :=
    fun _ _ => rfl
  have hGpos : ∀ σ j, 0 < G.val σ j := by
    intro σ j
    simp only [hG, labelGadget]
    apply mul_pos hη
    cases j with
    | none => simpa using hK
    | some τ => simp only [Option.elim_some]; split_ifs <;> linarith
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have h1β : 0 < 1 - β := by linarith
  have hcross : ∀ (p : Fin d × L) (q : Fin d × Option L), p.1 ≠ q.1 → x p q = 0 := by
    intro p q hne
    by_contra hpos
    have hp := lt_of_le_of_ne (hx p q).1 (Ne.symm hpos)
    have k1 := htop p q hp (q.1, p.2)
    rw [hbid', hbid', if_neg hne, if_pos (rfl : (q.1, p.2).1 = q.1), mul_zero] at k1
    have : 0 < (1 - β) * (m (q.1, p.2) * G.val p.2 q.2) :=
      mul_pos h1β (mul_pos (by linarith [(hm (q.1, p.2)).1]) (hGpos _ _))
    linarith
  refine conservative_ext_approx G G' eN eS β m x ?_ rfl ?_ ?_ ?_
    ⟨hm, hx, htop, hsum, hros, hpace⟩
  · intro σ j; rw [heN, heS, hval']; simp
  · intro σ j
    simp only [heN, heS]
    apply le_antisymm
    · apply lgr_ho_le G' m _ _ (lgr_ho_nonneg _ _ _ _)
      rintro ⟨pk, pσ⟩ hp
      rw [hbid']
      by_cases hk : pk = k
      · subst hk
        have hpσ : pσ ≠ σ := fun h => hp (by rw [h])
        have := lgr_bid_le_ho G (fun σ' => m (pk, σ')) hpσ j
        simpa [Instance.bid] using this
      · have : (if (pk, pσ).1 = (k, j).1 then G.val (pk, pσ).2 (k, j).2 else 0) = 0 :=
          if_neg hk
        rw [this, mul_zero]
        exact lgr_ho_nonneg _ _ _ _
    · apply lgr_ho_le G _ σ j (lgr_ho_nonneg _ _ _ _)
      intro σ' hσ'
      have hne : (k, σ') ≠ (k, σ) := fun h => hσ' (Prod.ext_iff.1 h).2
      have := lgr_bid_le_ho G' m hne (k, j)
      rw [hbid'] at this
      simpa [Instance.bid] using this
  · intro σ j' hj'
    apply hcross
    intro he
    apply hj'
    refine ⟨j'.2, ?_⟩
    rw [heS]
    rw [heN] at he
    exact Prod.ext he rfl
  · intro p j hp
    apply hcross
    intro he
    apply hp
    refine ⟨p.2, ?_⟩
    rw [heN]
    rw [heS] at he
    exact Prod.ext he.symm rfl
