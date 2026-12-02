-- Prove2me | solution 1 for RoundOptVSS.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:09:20.130098+00:00
-- url     : https://prove2.me/submissions/d755218c-cb1d-4fc0-942a-44e5738d327b

import Mathlib
import Definitions.hex_8a.hex_de.Def_RoundOptVSS_Recovery

section
open Classical

namespace RoundOptVSS.Dev.L84

open RoundOptVSS

variable {𝔼 : Type} [Field 𝔼] {n m : ℕ}

structure Hyp (lam : 𝔼) (Cdep : Fin n → Option (Fin m → 𝔼)) (ρ : Fin n → Fin m → 𝔼)
    (C : Finset (Fin n)) (c : KeyAssign 𝔼 n m)
    (D : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼))
    (S : Fin n → Finset (Fin n) → KeyAssign 𝔼 n m → SearchMode → Option (KeyAssign 𝔼 n m))
    (Dst : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼)) : Prop where
  hc : ∀ j, c j = keyOf lam (Cdep j) (some (ρ j))
  hS1 : ∀ a Z c' b k, S a Z c' b = some k →
    k ∈ KSet Cdep Z c' ∧ (D a k = none ↔ b = SearchMode.rej)
  hS2 : ∀ a Z c' b, S a Z c' b = none →
    ∀ k ∈ KSet Cdep Z c', ¬ (D a k = none ↔ b = SearchMode.rej)
  hcorr : ∀ a, a ∉ C → ∀ k : KeyAssign 𝔼 n m, (∀ j, j ∉ C → k j = c j) → D a k ≠ none
  hval : ∀ a k r, (∀ j, j ∉ C → k j = c j) → D a k = some r → r = ρ a
  hnone : ∀ a k, (∀ j, j ∉ C → k j = c j) → (D a k = none ↔ Dst a k = none)

variable {lam : 𝔼} {Cdep : Fin n → Option (Fin m → 𝔼)} {ρ : Fin n → Fin m → 𝔼}
  {C : Finset (Fin n)} {c : KeyAssign 𝔼 n m}
  {D : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼)}
  {S : Fin n → Finset (Fin n) → KeyAssign 𝔼 n m → SearchMode → Option (KeyAssign 𝔼 n m)}
  {Dst : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼)}

theorem c_none (H : Hyp lam Cdep ρ C c D S Dst) {j : Fin n} (h : Cdep j = none) : c j = none := by
  rw [H.hc]; simp [keyOf, h]

theorem c_mem (H : Hyp lam Cdep ρ C c D S Dst) (Z : Finset (Fin n)) (κ : KeyAssign 𝔼 n m)
    (hκ : ∀ j, j ∉ Z → κ j = c j) : c ∈ KSet Cdep Z κ :=
  ⟨fun j hj => c_none H hj, fun j hj => (hκ j hj).symm⟩

theorem kset_hc (Z u : Finset (Fin n)) (κ k : KeyAssign 𝔼 n m) (hZ : Z ⊆ C) (hu : u ⊆ C)
    (hκ : ∀ j, j ∉ u → κ j = c j) (hk : k ∈ KSet Cdep Z κ) : ∀ j, j ∉ C → k j = c j := by
  intro j hj
  rw [hk.2 j (fun h => hj (hZ h))]
  exact hκ j (fun h => hj (hu h))

theorem find_some {Z : Finset (Fin n)} {κ : KeyAssign 𝔼 n m} {a : Fin n}
    (h : (List.finRange n).find? (fun a => decide (a ∉ Z ∧ (S a Z κ .rej).isSome)) = some a) :
    a ∉ Z ∧ ∃ k, S a Z κ .rej = some k := by
  have := List.find?_some h
  simp only [decide_eq_true_eq, Option.isSome_iff_exists] at this
  exact this

theorem find_none {Z : Finset (Fin n)} {κ : KeyAssign 𝔼 n m}
    (h : (List.finRange n).find? (fun a => decide (a ∉ Z ∧ (S a Z κ .rej).isSome)) = none) :
    ∀ a, a ∉ Z → S a Z κ .rej = none := by
  intro a ha
  rw [List.find?_eq_none] at h
  have := h a (List.mem_finRange a)
  simp only [decide_eq_true_eq, not_and, Option.not_isSome_iff_eq_none] at this
  exact this ha

theorem closeLoop_sub (κ : KeyAssign 𝔼 n m) (f : ℕ) :
    ∀ Z : Finset (Fin n), Z ⊆ closeLoop S κ f Z := by
  induction f with
  | zero => intro Z; simp [closeLoop]
  | succ f ih =>
    intro Z
    simp only [closeLoop]
    split
    · exact (Finset.subset_insert _ Z).trans (ih _)
    · exact subset_rfl

theorem closeLoop_C (H : Hyp lam Cdep ρ C c D S Dst) (u : Finset (Fin n)) (κ : KeyAssign 𝔼 n m)
    (hu : u ⊆ C) (hκ : ∀ j, j ∉ u → κ j = c j) (f : ℕ) :
    ∀ Z : Finset (Fin n), Z ⊆ C → closeLoop S κ f Z ⊆ C := by
  induction f with
  | zero => intro Z hZ; simpa [closeLoop] using hZ
  | succ f ih =>
    intro Z hZ
    simp only [closeLoop]
    split
    · next a hfind =>
      obtain ⟨haZ, k, hk⟩ := find_some hfind
      have hk1 := H.hS1 _ _ _ _ _ hk
      have haC : a ∈ C := by
        by_contra haC
        exact H.hcorr a haC k (kset_hc Z u κ k hZ hu hκ hk1.1) (hk1.2.2 rfl)
      refine ih _ ?_
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haC
      · exact hZ hx
    · exact hZ

theorem closeLoop_fixed (κ : KeyAssign 𝔼 n m) (f : ℕ) :
    ∀ Z : Finset (Fin n), n ≤ f + Z.card →
      ∀ a, a ∉ closeLoop S κ f Z → S a (closeLoop S κ f Z) κ .rej = none := by
  induction f with
  | zero =>
    intro Z hZ a ha
    exfalso
    apply ha
    have : Z = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ Z
      simp only [Fintype.card_fin] at this ⊢
      omega
    simp [closeLoop, this]
  | succ f ih =>
    intro Z hZ a ha
    revert ha
    simp only [closeLoop]
    split
    · next b hfind =>
      obtain ⟨hbZ, _⟩ := find_some hfind
      refine ih _ ?_ a
      rw [Finset.card_insert_of_notMem hbZ]
      omega
    · next hfind =>
      exact fun ha => find_none hfind a ha

theorem phi_fix_mem {Z0 : Finset (Fin n)} (hfix : Phi Cdep c Dst Z0 = Z0) {a : Fin n}
    (h : ∃ k ∈ KSet Cdep Z0 c, Dst a k = none) : a ∈ Z0 := by
  rw [← hfix]
  unfold Phi
  exact Finset.mem_union_right _ (by simpa using h)

theorem closeLoop_le (H : Hyp lam Cdep ρ C c D S Dst) (u Z0 : Finset (Fin n))
    (κ : KeyAssign 𝔼 n m) (hZ0 : Z0 ⊆ C) (hfix : Phi Cdep c Dst Z0 = Z0) (huZ : u ⊆ Z0)
    (hκ : ∀ j, j ∉ u → κ j = c j) (f : ℕ) :
    ∀ Z : Finset (Fin n), Z ⊆ Z0 → closeLoop S κ f Z ⊆ Z0 := by
  induction f with
  | zero => intro Z hZ; simpa [closeLoop] using hZ
  | succ f ih =>
    intro Z hZ
    simp only [closeLoop]
    split
    · next a hfind =>
      obtain ⟨haZ, k, hk⟩ := find_some hfind
      have hk1 := H.hS1 _ _ _ _ _ hk
      have hkc : ∀ j, j ∉ Z0 → k j = c j := by
        intro j hj
        rw [hk1.1.2 j (fun h => hj (hZ h))]
        exact hκ j (fun h => hj (huZ h))
      have haZ0 : a ∈ Z0 := by
        refine phi_fix_mem hfix ⟨k, ⟨hk1.1.1, hkc⟩, ?_⟩
        exact (H.hnone a k (fun j hj => hkc j (fun h => hj (hZ0 h)))).mp (hk1.2.2 rfl)
      refine ih _ ?_
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haZ0
      · exact hZ hx
    · exact hZ

/-- state invariant -/
def P (C : Finset (Fin n)) (c : KeyAssign 𝔼 n m) (t : Finset (Fin n) × KeyAssign 𝔼 n m) : Prop :=
  t.1 ⊆ C ∧ ∀ j, j ∉ t.1 → t.2 j = c j

theorem recoverStep_inv (H : Hyp lam Cdep ρ C c D S Dst) (Z : Finset (Fin n)) (hZ : Z ⊆ C)
    (t : Finset (Fin n) × KeyAssign 𝔼 n m) (a : Fin n) (ht : P C c t) :
    P C c (recoverStep lam Cdep D S Z t a) := by
  unfold recoverStep
  split
  · next k hk =>
    split
    · next r hr =>
      have hk1 := H.hS1 _ _ _ _ _ hk
      have hkc := kset_hc Z t.1 t.2 k hZ ht.1 ht.2 hk1.1
      have hra := H.hval a k r hkc hr
      refine ⟨(Finset.erase_subset _ _).trans ht.1, ?_⟩
      intro j hj
      by_cases hja : j = a
      · subst hja
        simp [hra, H.hc]
      · have : j ∉ t.1 := fun h => hj (Finset.mem_erase.mpr ⟨hja, h⟩)
        simp [Function.update_of_ne hja, ht.2 j this]
    · exact ht
  · exact ht

theorem fold_inv (H : Hyp lam Cdep ρ C c D S Dst) (Z : Finset (Fin n)) (hZ : Z ⊆ C)
    (l : List (Fin n)) :
    ∀ t : Finset (Fin n) × KeyAssign 𝔼 n m, P C c t →
      P C c (l.foldl (recoverStep lam Cdep D S Z) t) := by
  induction l with
  | nil => intro t ht; exact ht
  | cons a l ih =>
    intro t ht
    exact ih _ (recoverStep_inv H Z hZ t a ht)

theorem step_sub (Z : Finset (Fin n)) (t : Finset (Fin n) × KeyAssign 𝔼 n m) (a : Fin n) :
    (recoverStep lam Cdep D S Z t a).1 ⊆ t.1 := by
  unfold recoverStep
  split
  · split
    · exact Finset.erase_subset _ _
    · exact subset_rfl
  · exact subset_rfl

theorem fold_sub (Z : Finset (Fin n)) (l : List (Fin n)) :
    ∀ t : Finset (Fin n) × KeyAssign 𝔼 n m,
      (l.foldl (recoverStep lam Cdep D S Z) t).1 ⊆ t.1 := by
  induction l with
  | nil => intro t; exact subset_rfl
  | cons a l ih =>
    intro t
    exact (ih _).trans (step_sub Z t a)

theorem step_noop (Z : Finset (Fin n)) (t : Finset (Fin n) × KeyAssign 𝔼 n m) (a : Fin n)
    (ha : a ∈ t.1) (h : (recoverStep lam Cdep D S Z t a).1 = t.1) :
    recoverStep lam Cdep D S Z t a = t := by
  revert h
  unfold recoverStep
  split
  · split
    · intro h
      exfalso
      simp only at h
      have := (Finset.erase_eq_self (a := a) (s := t.1)).mp h
      exact this ha
    · intro _; rfl
  · intro _; rfl

theorem fold_noop (Z : Finset (Fin n)) (l : List (Fin n)) :
    ∀ t : Finset (Fin n) × KeyAssign 𝔼 n m,
      (∀ b ∈ l, b ∈ t.1) →
      (l.foldl (recoverStep lam Cdep D S Z) t).1 = t.1 →
      ∀ a ∈ l, recoverStep lam Cdep D S Z t a = t := by
  induction l with
  | nil => intro t _ _ a ha; simp at ha
  | cons b l ih =>
    intro t hl h a ha
    have h1 : (recoverStep lam Cdep D S Z t b).1 = t.1 := by
      apply Finset.Subset.antisymm (step_sub Z t b)
      rw [← h]
      exact fold_sub Z l _
    have hb := step_noop Z t b (hl b List.mem_cons_self) h1
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · simp only [List.foldl_cons] at h
      rw [hb] at h
      exact ih t (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h a ha


theorem init_inv (H : Hyp lam Cdep ρ C c D S Dst) (Rhat : Fin n → Option (Fin m → 𝔼))
    (hR : ∀ j, j ∉ C → Rhat j = some (ρ j)) : P C c (p9Init lam Cdep D Rhat) := by
  have hraw : ∀ j, j ∉ C → keyOf lam (Cdep j) (Rhat j) = c j := by
    intro j hj
    rw [hR j hj, H.hc]
  unfold P p9Init
  refine ⟨?_, ?_⟩
  · intro j hj
    by_contra hjC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact H.hcorr j hjC _ hraw hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hj
    simp only [hr]
    rw [H.hval j _ r hraw hr, H.hc]

theorem final (H : Hyp lam Cdep ρ C c D S Dst) (Z0 : Finset (Fin n)) (hZ0 : Z0 ⊆ C)
    (hfix : Phi Cdep c Dst Z0 = Z0) (hleast : ∀ Z, Z ⊆ C → Phi Cdep c Dst Z ⊆ Z → Z0 ⊆ Z)
    (s : Finset (Fin n) × KeyAssign 𝔼 n m) (hP : P C c s)
    (hnoop : ∀ a ∈ s.1, S a (closeLoop S s.2 (n + 1) s.1) s.2 .acc = none) :
    starOf (closeLoop S s.2 (n + 1) s.1) s.2 = starOf Z0 c := by
  have hsub := closeLoop_sub (S := S) s.2 (n + 1) s.1
  have hZC := closeLoop_C H s.1 s.2 hP.1 hP.2 (n + 1) s.1 hP.1
  have hfixed := closeLoop_fixed (S := S) s.2 (n + 1) s.1 (by omega)
  generalize hZdef : closeLoop S s.2 (n + 1) s.1 = Z at hsub hZC hfixed hnoop
  have h1 : Z0 ⊆ Z := by
    refine hleast Z hZC ?_
    unfold Phi
    refine Finset.union_subset subset_rfl ?_
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨k, hk, hkn⟩ := ha
    by_contra haZ
    have hk' : k ∈ KSet Cdep Z s.2 := by
      refine ⟨hk.1, fun j hj => ?_⟩
      rw [hk.2 j hj]
      exact (hP.2 j (fun h => hj (hsub h))).symm
    have hkc : ∀ j, j ∉ C → k j = c j := fun j hj => hk.2 j (fun h => hj (hZC h))
    exact H.hS2 _ _ _ _ (hfixed a haZ) k hk' ⟨fun _ => rfl, fun _ => (H.hnone a k hkc).mpr hkn⟩
  have h2 : s.1 ⊆ Z0 := by
    intro a ha
    by_contra haZ0
    have hS := H.hS2 _ _ _ _ (hnoop a ha) c (c_mem H Z s.2 (fun j hj => hP.2 j (fun h => hj (hsub h))))
    have hDc : D a c = none := by
      by_contra hne
      exact hS ⟨fun h => absurd h hne, fun h => by cases h⟩
    have hn := (H.hnone a c (fun j _ => rfl)).mp hDc
    exact haZ0 (phi_fix_mem hfix ⟨c, c_mem H Z0 c (fun _ _ => rfl), hn⟩)
  have h3 : Z ⊆ Z0 := by
    rw [← hZdef]
    exact closeLoop_le (S := S) H s.1 Z0 s.2 hZ0 hfix h2 hP.2 (n + 1) s.1 h2
  have h4 : Z = Z0 := Finset.Subset.antisymm h3 h1
  subst h4
  funext j
  unfold starOf
  by_cases hj : j ∈ Z
  · simp [hj]
  · simp only [hj, if_false]
    exact hP.2 j (fun h => hj (hsub h))

theorem loop_correct (H : Hyp lam Cdep ρ C c D S Dst) (Z0 : Finset (Fin n)) (hZ0 : Z0 ⊆ C)
    (hfix : Phi Cdep c Dst Z0 = Z0) (hleast : ∀ Z, Z ⊆ C → Phi Cdep c Dst Z ⊆ Z → Z0 ⊆ Z)
    (f : ℕ) : ∀ s : Finset (Fin n) × KeyAssign 𝔼 n m, P C c s → s.1.card ≤ f →
      p9Loop lam Cdep D S f s = starOf Z0 c := by
  induction f with
  | zero =>
    intro s hP hc
    have h0 : s.1 = ∅ := Finset.card_eq_zero.mp (by omega)
    simp only [p9Loop]
    exact final H Z0 hZ0 hfix hleast s hP (fun a ha => by rw [h0] at ha; simp at ha)
  | succ f ih =>
    intro s hP hc
    have hZC := closeLoop_C H s.1 s.2 hP.1 hP.2 (n + 1) s.1 hP.1
    simp only [p9Loop]
    split_ifs with h
    · refine final H Z0 hZ0 hfix hleast s hP ?_
      intro a ha
      have hl : ∀ b ∈ (List.finRange n).filter (fun a => decide (a ∈ s.1)), b ∈ s.1 := by
        intro b hb
        simpa using hb
      have hstep := fold_noop (lam := lam) (Cdep := Cdep) (D := D) (S := S)
        (closeLoop S s.2 (n + 1) s.1) _ s hl h a (by simpa using ha)
      revert hstep
      unfold recoverStep
      split
      · next k hk =>
        split
        · next r hr =>
          intro hs
          exfalso
          have h1 := congrArg Prod.fst hs
          simp only at h1
          exact (Finset.erase_eq_self.mp h1) ha
        · next hr =>
          intro _
          have hk1 := H.hS1 _ _ _ _ _ hk
          exfalso
          have : D a k = none := hr
          have := hk1.2.1 this
          cases this
      · intro _; assumption
    · refine ih _ (fold_inv H _ hZC _ s hP) ?_
      have hsub := fold_sub (lam := lam) (Cdep := Cdep) (D := D) (S := S)
        (closeLoop S s.2 (n + 1) s.1) ((List.finRange n).filter (fun a => decide (a ∈ s.1))) s
      have : (recoverAll lam Cdep D S (closeLoop S s.2 (n + 1) s.1) s).1 ⊂ s.1 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h⟩
      have := Finset.card_lt_card this
      omega

end RoundOptVSS.Dev.L84
end

section
open Classical

namespace RoundOptVSS.Dev.L84

open RoundOptVSS

variable {𝔼 : Type} [Field 𝔼] {n m : ℕ}

theorem phi_mono (Cdep : Fin n → Option (Fin m → 𝔼)) (c : KeyAssign 𝔼 n m)
    (D : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼)) :
    Monotone (Phi Cdep c D) := by
  intro Z Z' h a ha
  unfold Phi at ha ⊢
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ (h ha)
  · refine Finset.mem_union_right _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨k, hk, hkn⟩ := ha
    exact ⟨k, ⟨hk.1, fun j hj => hk.2 j (fun hh => hj (h hh))⟩, hkn⟩

theorem exists_lfp (Φ : Finset (Fin n) → Finset (Fin n)) (hΦ : Monotone Φ) :
    ∃ Z0, Φ Z0 = Z0 ∧ ∀ Z, Φ Z ⊆ Z → Z0 ⊆ Z := by
  let T := Finset.univ.filter (fun Z : Finset (Fin n) => Φ Z ⊆ Z)
  let Z0 : Finset (Fin n) := T.inf id
  have hle : ∀ Z, Φ Z ⊆ Z → Z0 ⊆ Z := fun Z hZ =>
    Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩)
  have h1 : Φ Z0 ⊆ Z0 := by
    refine Finset.le_inf fun Z hZ => ?_
    have hZ' := (Finset.mem_filter.mp hZ).2
    exact (hΦ (hle Z hZ')).trans hZ'
  have h2 : Z0 ⊆ Φ Z0 := hle _ (hΦ h1)
  exact ⟨Z0, Finset.Subset.antisymm h1 h2, hle⟩

end RoundOptVSS.Dev.L84

namespace RoundOptVSS

open RoundOptVSS.Dev.L84

theorem chk_lemma_8_4 {𝔼 : Type} [Field 𝔼] {n m : ℕ} {Op : Type}
    (C : Finset (Fin n)) (lam : 𝔼) (Cdep : Fin n → Option (Fin m → 𝔼))
    (ρ : Fin n → Fin m → 𝔼)
    (Dm : Fin n → Fin n → (Fin n → Op) → KeyAssign 𝔼 n m → Option (Fin m → 𝔼))
    (Srch : Fin n → Fin n → (Fin n → Op) → Finset (Fin n) → KeyAssign 𝔼 n m → SearchMode →
      Option (KeyAssign 𝔼 n m))
    (τ : Fin n → Fin n → Op)
    (hS : ∀ i a τa Z c b,
      (∀ k, Srch i a τa Z c b = some k →
        k ∈ KSet Cdep Z c ∧ (Dm i a τa k = none ↔ b = SearchMode.rej)) ∧
      (Srch i a τa Z c b = none →
        ∀ k ∈ KSet Cdep Z c, ¬ (Dm i a τa k = none ↔ b = SearchMode.rej)))
    (ha : ∀ a (k : KeyAssign 𝔼 n m), (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      (∀ i, i ∉ C → Dm i a (τ a) k = none) ∨ (∀ i, i ∉ C → Dm i a (τ a) k = some (ρ a)))
    (hcorr : ∀ a, a ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
        ∀ i, i ∉ C → Dm i a (τ a) k = some (ρ a))
    (hb : ∀ a i, i ∉ C → ∀ k : KeyAssign 𝔼 n m,
      (∀ j, j ∉ C → k j = keyOf lam (Cdep j) (some (ρ j))) →
      ∀ τ₁ τ₂ : Fin n → Op, (∀ j, j ∉ C → τ₁ j = τ a j) → (∀ j, j ∉ C → τ₂ j = τ a j) →
        (Dm i a τ₁ k = none ↔ Dm i a τ₂ k = none)) :
    let c : KeyAssign 𝔼 n m := fun j => keyOf lam (Cdep j) (some (ρ j))
    ∃ Z0 : Finset (Fin n), Z0 ⊆ C ∧
      (∀ i0, i0 ∉ C → ∀ τ' : Fin n → Fin n → Op, (∀ a j, j ∉ C → τ' a j = τ a j) →
        IsLeastFixedPoint (Phi Cdep c (fun a => Dm i0 a (τ' a))) Z0) ∧
      (∀ j, j ∉ C → starOf Z0 c j = c j) ∧
      ∀ i, i ∉ C → ∀ Rhat : Fin n → Option (Fin m → 𝔼), (∀ j, j ∉ C → Rhat j = some (ρ j)) →
        protocol9Assign lam Cdep (fun a => Dm i a (τ a)) (fun a => Srch i a (τ a)) Rhat =
          starOf Z0 c := by
  intro c
  by_cases hex : ∃ i0, i0 ∉ C
  · obtain ⟨is, his⟩ := hex
    let Dst : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼) := fun a => Dm is a (τ a)
    have H : ∀ i, i ∉ C → Hyp lam Cdep ρ C c (fun a => Dm i a (τ a))
        (fun a => Srch i a (τ a)) Dst := by
      intro i hi
      refine ⟨fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro a Z c' b k hk
        exact (hS i a (τ a) Z c' b).1 k hk
      · intro a Z c' b hk
        exact (hS i a (τ a) Z c' b).2 hk
      · intro a hac k hk hn
        have := hcorr a hac k hk i hi
        rw [this] at hn
        cases hn
      · intro a k r hk hr
        rcases ha a k hk with h | h
        · rw [h i hi] at hr
          cases hr
        · rw [h i hi] at hr
          exact (Option.some.inj hr).symm
      · intro a k hk
        rcases ha a k hk with h | h
        · simp only [Dst, h i hi, h is his]
        · simp only [Dst, h i hi, h is his]
    obtain ⟨Z0, hfix, hlfp⟩ := exists_lfp (Phi Cdep c Dst) (phi_mono Cdep c Dst)
    have hphiC : Phi Cdep c Dst C ⊆ C := by
      intro a haC
      unfold Phi at haC
      rcases Finset.mem_union.mp haC with h | h
      · exact h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        obtain ⟨k, hk, hkn⟩ := h
        by_contra hnc
        exact (H is his).hcorr a hnc k (fun j hj => hk.2 j (fun h => hj h))
          (((H is his).hnone a k (fun j hj => hk.2 j (fun h => hj h))).mpr hkn)
    have hZ0C : Z0 ⊆ C := hlfp C hphiC
    have hleast : ∀ Z, Z ⊆ C → Phi Cdep c Dst Z ⊆ Z → Z0 ⊆ Z :=
      fun Z _ hZ => hlfp Z hZ
    have hagree : ∀ i0, i0 ∉ C → ∀ τ' : Fin n → Fin n → Op, (∀ a j, j ∉ C → τ' a j = τ a j) →
        ∀ Z, Z ⊆ C → Phi Cdep c (fun a => Dm i0 a (τ' a)) Z = Phi Cdep c Dst Z := by
      intro i0 hi0 τ' hτ' Z hZ
      unfold Phi
      refine congrArg _ ?_
      apply Finset.filter_congr
      intro a _
      refine exists_congr fun k => and_congr_right fun hk => ?_
      have hkc : ∀ j, j ∉ C → k j = c j := fun j hj => hk.2 j (fun h => hj (hZ h))
      have h1 := hb a i0 hi0 k hkc (τ' a) (τ a) (hτ' a) (fun _ _ => rfl)
      exact h1.trans ((H i0 hi0).hnone a k hkc)
    refine ⟨Z0, hZ0C, ?_, ?_, ?_⟩
    · intro i0 hi0 τ' hτ'
      refine ⟨?_, ?_⟩
      · rw [hagree i0 hi0 τ' hτ' _ hZ0C]; exact hfix
      · intro Z' hZ'
        have hW : Z' ∩ C ⊆ C := Finset.inter_subset_right
        have hle : Phi Cdep c Dst (Z' ∩ C) ⊆ Z' ∩ C := by
          refine Finset.subset_inter ?_ ((phi_mono Cdep c Dst Finset.inter_subset_right).trans hphiC)
          have h5 := phi_mono Cdep c (fun a => Dm i0 a (τ' a)) (Finset.inter_subset_left : Z' ∩ C ⊆ Z')
          rw [hZ', hagree i0 hi0 τ' hτ' _ hW] at h5
          exact h5
        exact (hlfp _ hle).trans Finset.inter_subset_left
    · intro j hj
      have : j ∉ Z0 := fun h => hj (hZ0C h)
      simp [starOf, this]
    · intro i hi Rhat hR
      unfold protocol9Assign
      exact loop_correct (H i hi) Z0 hZ0C hfix hleast (n + 1) _ (init_inv (H i hi) Rhat hR)
        ((Finset.card_le_univ _).trans (by simp))
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_⟩
    · intro i0 hi0; exact absurd (by by_contra h; exact hex ⟨i0, h⟩) hi0
    · intro j hj; exact absurd (by by_contra h; exact hex ⟨j, h⟩) hj
    · intro i hi; exact absurd (by by_contra h; exact hex ⟨i, h⟩) hi

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.chk_lemma_8_4 := @RoundOptVSS.chk_lemma_8_4
