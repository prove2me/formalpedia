-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:23:10.431209+00:00
-- url     : https://prove2.me/submissions/fd93a820-67cd-44db-b61b-6d37ab93a3c1

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
open MultiplierAssoc206.Resolution
namespace SUBAux
variable {α β : Type}
theorem deriv_append (Φ : CNF α) (l : List (Clause α)) (c : Clause α) :
    IsDerivation Φ (l ++ [c]) ↔ IsDerivation Φ l ∧
      (c ∈ Φ ∨ ∃ a ∈ l, ∃ b ∈ l, IsResolvent a b c) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk
      have hk' : k < (l ++ [c]).length := by simp; omega
      rcases h k hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa [List.getElem_append_left hk] using h1
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hk, List.getElem_append_left (lt_trans hi hk),
          List.getElem_append_left (lt_trans hj hk)] using hr
    · have hk' : l.length < (l ++ [c]).length := by simp
      rcases h l.length hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa using h1
      · right
        refine ⟨l[i], List.getElem_mem _, l[j], List.getElem_mem _, ?_⟩
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hr
  · rintro ⟨h, hc⟩ k hk
    simp at hk
    rcases Nat.lt_or_ge k l.length with hkl | hkl
    · rcases h k hkl with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa [List.getElem_append_left hkl] using h1
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hkl, List.getElem_append_left (lt_trans hi hkl),
          List.getElem_append_left (lt_trans hj hkl)] using hr
    · have hke : k = l.length := by omega
      subst hke
      rcases hc with h1 | ⟨a, ha, b, hb, hr⟩
      · left; simpa using h1
      · right
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hr
theorem deriv_take (Φ : CNF α) (l : List (Clause α)) (h : IsDerivation Φ l) (n : ℕ) :
    IsDerivation Φ (l.take n) := by
  intro k hk
  have hk' : k < l.length := by simp at hk; omega
  rcases h k hk' with h1 | ⟨i, j, hi, hj, hr⟩
  · left; simpa using h1
  · right
    refine ⟨i, j, hi, hj, ?_⟩
    simpa using hr
theorem mem_substLits (σ : Substitution α β) (C : Clause α) (m : Literal β) :
    m ∈ C.substLits σ ↔ ∃ l ∈ C, l.subst σ = Sum.inr m := by
  unfold Clause.substLits
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    refine ⟨l, hl, ?_⟩
    revert hm
    rcases l.subst σ with c | m' <;> simp
    intro h; rw [h]
  · rintro ⟨l, hl, hm⟩
    exact ⟨l, hl, by rw [hm]; simp⟩
theorem substLits_mono (σ : Substitution α β) {C C' : Clause α} (h : C ⊆ C') :
    C.substLits σ ⊆ C'.substLits σ := by
  intro m hm
  rw [mem_substLits] at *
  obtain ⟨l, hl, e⟩ := hm
  exact ⟨l, h hl, e⟩
theorem taut_mono {S S' : Clause β} (h : S ⊆ S') (hS : IsTautology S) : IsTautology S' := by
  obtain ⟨x, h1, h2⟩ := hS
  exact ⟨x, h h1, h h2⟩
end SUBAux
open MultiplierAssoc206.Resolution
open Classical
namespace SUB55
variable {α : Type}
theorem deriv_concat (Φ : CNF α) (l1 : List (Clause α)) (h1 : IsDerivation Φ l1) :
    ∀ l2, IsDerivation Φ l2 → IsDerivation Φ (l1 ++ l2) := by
  intro l2
  induction l2 using List.reverseRecOn with
  | nil => intro _; simpa using h1
  | append_singleton l c ih =>
    intro h
    obtain ⟨hl, hc⟩ := (SUBAux.deriv_append Φ l c).1 h
    rw [← List.append_assoc]
    refine (SUBAux.deriv_append Φ _ c).2 ⟨ih hl, ?_⟩
    rcases hc with hc | ⟨a, ha, b, hb, hr⟩
    · exact Or.inl hc
    · exact Or.inr ⟨a, List.mem_append_right _ ha, b, List.mem_append_right _ hb, hr⟩
theorem derivWidth_le_iff (π : List (Clause α)) (W : ℕ) :
    derivWidth π ≤ W ↔ ∀ C ∈ π, C.card ≤ W := by
  induction π with
  | nil => simp [derivWidth]
  | cons C π ih =>
    unfold derivWidth at ih ⊢
    simp only [List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    rw [ih]
def Der (Φ : CNF α) (W : ℕ) (C : Clause α) : Prop :=
  ∃ π, IsDerivation Φ π ∧ π.getLast? = some C ∧ derivWidth π ≤ W
theorem mem_of_last {π : List (Clause α)} {C : Clause α} (h : π.getLast? = some C) : C ∈ π := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp
theorem der_axiom (Φ : CNF α) (W : ℕ) (C : Clause α) (hC : C ∈ Φ) (hW : C.card ≤ W) :
    Der Φ W C := by
  refine ⟨[C], fun k hk => ?_, by simp, ?_⟩
  · simp at hk; subst hk; left; simpa using hC
  · rw [derivWidth_le_iff]; simpa using hW
theorem der_res (Φ : CNF α) (W : ℕ) (C1 C2 R : Clause α) (h1 : Der Φ W C1) (h2 : Der Φ W C2)
    (hr : IsResolvent C1 C2 R) (hR : R.card ≤ W) : Der Φ W R := by
  obtain ⟨π1, d1, l1, w1⟩ := h1
  obtain ⟨π2, d2, l2, w2⟩ := h2
  refine ⟨π1 ++ π2 ++ [R], (SUBAux.deriv_append _ _ _).2 ⟨deriv_concat _ _ d1 _ d2,
    Or.inr ⟨C1, List.mem_append_left _ (mem_of_last l1), C2,
      List.mem_append_right _ (mem_of_last l2), hr⟩⟩, by simp, ?_⟩
  rw [derivWidth_le_iff] at *
  intro C hC
  simp only [List.mem_append, List.mem_singleton] at hC
  rcases hC with (h | h) | h
  · exact w1 C h
  · exact w2 C h
  · rw [h]; exact hR
noncomputable def cl (a : α → Bool) (X : Finset α) : Clause α := X.image (fun x => (x, !a x))
theorem mem_cl (a : α → Bool) (X : Finset α) (m : Literal α) :
    m ∈ cl a X ↔ m.1 ∈ X ∧ m.2 = !a m.1 := by
  unfold cl; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨m.1, h1, by rw [← h2]⟩
theorem card_cl (a : α → Bool) (X : Finset α) : (cl a X).card ≤ X.card := Finset.card_image_le
theorem cl_mono (a : α → Bool) {X Y : Finset α} (h : X ⊆ Y) : cl a X ⊆ cl a Y := by
  intro m hm; rw [mem_cl] at *; exact ⟨h hm.1, hm.2⟩
theorem tree (Φ : CNF α) (W : ℕ) (Z : Finset α) : ∀ (X : Finset α) (a : α → Bool),
    (X ∪ Z).card ≤ W →
    (∀ a' : α → Bool, (∀ x ∈ X, a' x = a x) → ∃ E, Der Φ W E ∧ E ⊆ cl a' (X ∪ Z)) →
    ∃ E, Der Φ W E ∧ E ⊆ cl a X := by
  induction Z using Finset.induction_on with
  | empty =>
    intro X a _ h
    simpa using h a (fun _ _ => rfl)
  | insert z Z hz ih =>
    intro X a hcard h
    by_cases hzX : z ∈ X
    · have hs : X ∪ insert z Z = X ∪ Z := by
        rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hzX)]
      rw [hs] at hcard h
      exact ih X a hcard h
    · have hs : X ∪ insert z Z = insert z X ∪ Z := by
        rw [Finset.union_insert, Finset.insert_union]
      have key : ∀ b : Bool, ∃ E, Der Φ W E ∧
          ∀ m ∈ E, (m = (z, !b)) ∨ m ∈ cl a X := by
        intro b
        obtain ⟨E, hE, hEs⟩ := ih (insert z X) (Function.update a z b) (by rw [← hs]; exact hcard)
          (fun a' ha' => by
            rw [← hs]
            apply h a'
            intro x hx
            rw [ha' x (Finset.mem_insert_of_mem hx), Function.update_of_ne]
            rintro rfl; exact hzX hx)
        refine ⟨E, hE, fun m hm => ?_⟩
        have := (mem_cl _ _ m).1 (hEs hm)
        rcases Finset.mem_insert.1 this.1 with h1 | h1
        · left; obtain ⟨m1, m2⟩ := m; simp only at h1 this; subst h1
          simp [this.2]
        · right; rw [mem_cl]
          refine ⟨h1, ?_⟩
          rw [this.2, Function.update_of_ne]
          rintro rfl; exact hzX h1
      obtain ⟨Et, hEt, hEts⟩ := key true
      obtain ⟨Ef, hEf, hEfs⟩ := key false
      by_cases ht : (z, false) ∈ Et
      · by_cases hf : (z, true) ∈ Ef
        · refine ⟨Ef.erase (z, true) ∪ Et.erase (z, false), ?_, ?_⟩
          · have hsub : Ef.erase (z, true) ∪ Et.erase (z, false) ⊆ cl a X := by
              intro m hm
              rcases Finset.mem_union.1 hm with hm | hm
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
                exact (hEfs m hm).resolve_left (by simpa using hne)
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
                exact (hEts m hm).resolve_left (by simpa using hne)
            refine der_res Φ W Ef Et _ hEf hEt ⟨z, hf, ht, rfl⟩ ?_
            calc _ ≤ (cl a X).card := Finset.card_le_card hsub
              _ ≤ X.card := card_cl a X
              _ ≤ (X ∪ insert z Z).card := Finset.card_le_card Finset.subset_union_left
              _ ≤ W := hcard
          · intro m hm
            rcases Finset.mem_union.1 hm with hm | hm
            · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
              exact (hEfs m hm).resolve_left (by simpa using hne)
            · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
              exact (hEts m hm).resolve_left (by simpa using hne)
        · exact ⟨Ef, hEf, fun m hm => (hEfs m hm).resolve_left (by rintro rfl; exact hf (by simpa using hm))⟩
      · exact ⟨Et, hEt, fun m hm => (hEts m hm).resolve_left (by rintro rfl; exact ht (by simpa using hm))⟩
end SUB55
open MultiplierAssoc206.Resolution
open Classical
attribute [-instance] instDecidableEqSum
namespace SUB55
variable {α ι : Type}
def ext (F : ι → (α → Bool) → Bool) (a : α → Bool) : α ⊕ ι → Bool := Sum.elim a (fun f => F f a)
noncomputable def vars' (S : ι → Finset α) (D : Clause (α ⊕ ι)) : Finset α :=
  D.biUnion (fun l => Sum.elim (fun x => {x}) S l.1)
theorem mem_vars'_inl (S : ι → Finset α) {D : Clause (α ⊕ ι)} {x : α} {b : Bool}
    (h : (Sum.inl x, b) ∈ D) : x ∈ vars' S D :=
  Finset.mem_biUnion.2 ⟨_, h, by simp⟩
theorem sub_vars'_inr (S : ι → Finset α) {D : Clause (α ⊕ ι)} {f : ι} {b : Bool}
    (h : (Sum.inr f, b) ∈ D) : S f ⊆ vars' S D :=
  fun x hx => Finset.mem_biUnion.2 ⟨_, h, by simpa using hx⟩
theorem card_vars' (S : ι → Finset α) (Δ : ℕ) (hΔ : 1 ≤ Δ) (hS : ∀ f, (S f).card ≤ Δ)
    (D : Clause (α ⊕ ι)) : (vars' S D).card ≤ Δ * D.card := by
  unfold vars'
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ l ∈ D, (Sum.elim (fun x => ({x} : Finset α)) S l.1).card ≤ Δ := by
    intro l _
    rcases l with ⟨x | f, b⟩
    · simpa using hΔ
    · simpa using hS f
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp [mul_comm]
theorem gvars_res {β : Type} (V : β → Finset α) (D1 D2 : Clause β) (v : β) :
    (D1.erase (v, true) ∪ D2.erase (v, false)).biUnion (fun l => V l.1) ⊆
      D1.biUnion (fun l => V l.1) ∪ D2.biUnion (fun l => V l.1) := by
  intro x hx
  obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.1 hx
  rcases Finset.mem_union.1 hl with hl | hl
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_of_mem_erase hl, hx⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_of_mem_erase hl, hx⟩)
theorem agree (S : ι → Finset α) (F : ι → (α → Bool) → Bool)
    (hF : ∀ f (a a' : α → Bool), (∀ x ∈ S f, a x = a' x) → F f a = F f a')
    (D : Clause (α ⊕ ι)) (a a' : α → Bool) (h : ∀ x ∈ vars' S D, a' x = a x) :
    ClauseSat (ext F a') D ↔ ClauseSat (ext F a) D := by
  have hl : ∀ l ∈ D, ext F a' l.1 = ext F a l.1 := by
    intro l hlD
    rcases l with ⟨x | f, b⟩
    · exact h x (mem_vars'_inl S hlD)
    · exact hF f a' a (fun y hy => h y (sub_vars'_inr S hlD hy))
  unfold ClauseSat LitSat
  constructor
  · rintro ⟨l, hlD, e⟩; exact ⟨l, hlD, by rw [← hl l hlD]; exact e⟩
  · rintro ⟨l, hlD, e⟩; exact ⟨l, hlD, by rw [hl l hlD]; exact e⟩
theorem sound {β : Type} (b : β → Bool) (D1 D2 : Clause β) (v : β)
    (h : ¬ ClauseSat b (D1.erase (v, true) ∪ D2.erase (v, false))) :
    ¬ ClauseSat b D1 ∨ ¬ ClauseSat b D2 := by
  cases hb : b v
  · left
    rintro ⟨l, hl, hs⟩
    by_cases hlv : l = (v, true)
    · subst hlv; unfold LitSat at hs; simp [hb] at hs
    · exact h ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hs⟩
  · right
    rintro ⟨l, hl, hs⟩
    by_cases hlv : l = (v, false)
    · subst hlv; unfold LitSat at hs; simp [hb] at hs
    · exact h ⟨l, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hs⟩
theorem inv [Fintype ι] (Φ : CNF α) (S : ι → Finset α) (F : ι → (α → Bool) → Bool)
    (hF : ∀ f (a a' : α → Bool), (∀ x ∈ S f, a x = a' x) → F f a = F f a')
    (Def : ι → CNF (α ⊕ ι))
    (hDef : ∀ f (a : α ⊕ ι → Bool),
      CNFSat a (Def f) ↔ a (Sum.inr f) = F f (fun x => a (Sum.inl x)))
    (W : ℕ) (π : List (Clause (α ⊕ ι))) :
    IsDerivation (Φ.extend Def) π → (∀ D ∈ π, 2 * (vars' S D).card ≤ W) →
    (∀ D ∈ π, D.card ≤ W) →
    ∀ D ∈ π, ∀ a : α → Bool, ¬ ClauseSat (ext F a) D →
      ∃ E, Der Φ W E ∧ E ⊆ cl a (vars' S D) := by
  induction π using List.reverseRecOn with
  | nil => intro _ _ _ D hD; simp at hD
  | append_singleton l c ih =>
    intro hπ hV hC
    obtain ⟨hl, hc⟩ := (SUBAux.deriv_append _ l c).1 hπ
    have ih' := ih hl (fun D hD => hV D (List.mem_append_left _ hD))
      (fun D hD => hC D (List.mem_append_left _ hD))
    intro D hD
    rcases List.mem_append.1 hD with hD | hD
    · exact ih' D hD
    rw [List.mem_singleton.1 hD]
    have hVc := hV c (by simp)
    have hCc := hC c (by simp)
    rcases hc with hc | ⟨a1, ha1, b1, hb1, hr⟩
    · unfold CNF.extend at hc
      simp only [Finset.mem_union] at hc
      rcases hc with hc | hc
      · unfold CNF.rename at hc
        obtain ⟨C, hCΦ, hCeq⟩ := Finset.mem_image.1 hc
        intro a ha
        refine ⟨C, der_axiom Φ W C hCΦ ?_, ?_⟩
        · refine le_trans (le_of_eq ?_) hCc
          rw [← hCeq]
          symm
          convert Finset.card_image_of_injective C (f := fun l : Literal α => ((Sum.inl l.1 : α ⊕ ι), l.2)) ?_
          intro l1 l2 h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at h
          exact Prod.ext h.1 h.2
        · intro l hl
          rw [mem_cl]
          obtain ⟨x, b⟩ := l
          have hmem : ((Sum.inl x : α ⊕ ι), b) ∈ c := by
            rw [← hCeq]; exact Finset.mem_image.2 ⟨(x, b), hl, rfl⟩
          refine ⟨mem_vars'_inl S hmem, ?_⟩
          by_contra hb
          apply ha
          refine ⟨_, hmem, ?_⟩
          unfold LitSat ext
          simp only [Sum.elim_inl]
          cases hax : a x <;> cases b <;> simp_all
      · simp only [Finset.mem_biUnion] at hc
        obtain ⟨f, _, hcf⟩ := hc
        intro a ha
        exfalso
        have := (hDef f (ext F a)).2 rfl
        exact ha (this c hcf)
    · obtain ⟨v, hp, hq, rfl⟩ := hr
      intro a ha
      have hsub : vars' S (a1.erase (v, true) ∪ b1.erase (v, false)) ⊆ vars' S a1 ∪ vars' S b1 :=
        gvars_res _ a1 b1 v
      have hV1 := hV a1 (List.mem_append_left _ ha1)
      have hV2 := hV b1 (List.mem_append_left _ hb1)
      apply tree Φ W (vars' S a1 ∪ vars' S b1) _ a
      · rw [Finset.union_eq_right.2 hsub]
        have := Finset.card_union_le (vars' S a1) (vars' S b1)
        omega
      · intro a' ha'
        have hfal : ¬ ClauseSat (ext F a') (a1.erase (v, true) ∪ b1.erase (v, false)) := by
          rwa [agree S F hF _ a a' ha']
        rw [Finset.union_eq_right.2 hsub]
        rcases sound _ a1 b1 v hfal with h | h
        · obtain ⟨E, hE, hEs⟩ := ih' a1 ha1 a' h
          exact ⟨E, hE, hEs.trans (cl_mono a' Finset.subset_union_left)⟩
        · obtain ⟨E, hE, hEs⟩ := ih' b1 hb1 a' h
          exact ⟨E, hE, hEs.trans (cl_mono a' Finset.subset_union_right)⟩
end SUB55
open SUB55 in
theorem solution {α ι : Type} [Fintype ι] (Φ : CNF α) (hΦ : Unsatisfiable Φ)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (S : ι → Finset α) (hS : ∀ f, (S f).card ≤ Δ)
    (F : ι → (α → Bool) → Bool)
    (hF : ∀ f (a a' : α → Bool), (∀ x ∈ S f, a x = a' x) → F f a = F f a')
    (Def : ι → CNF (α ⊕ ι))
    (hDefVars : ∀ f, ∀ C ∈ Def f, ∀ l ∈ C, l.1 = Sum.inr f ∨ ∃ x ∈ S f, l.1 = Sum.inl x)
    (hDef : ∀ f (a : α ⊕ ι → Bool),
      CNFSat a (Def f) ↔ a (Sum.inr f) = F f (fun x => a (Sum.inl x)))
    (π : List (Clause (α ⊕ ι)))
    (hπ : IsRefutation (Φ.extend Def) π) :
    (refWidth Φ : ℝ) / (2 * Δ) ≤ (derivWidth π : ℝ) := by
  have hcard : ∀ D ∈ π, D.card ≤ derivWidth π :=
    (derivWidth_le_iff π (derivWidth π)).1 le_rfl
  have hV : ∀ D ∈ π, 2 * (vars' S D).card ≤ 2 * Δ * derivWidth π := by
    intro D hD
    have h1 := card_vars' S Δ hΔ hS D
    have h2 := Nat.mul_le_mul_left Δ (hcard D hD)
    have : 2 * (vars' S D).card ≤ 2 * (Δ * derivWidth π) := by omega
    simpa [mul_assoc] using this
  have hC : ∀ D ∈ π, D.card ≤ 2 * Δ * derivWidth π := by
    intro D hD
    have := hcard D hD
    have : derivWidth π ≤ 2 * Δ * derivWidth π := by
      calc derivWidth π = 1 * derivWidth π := by ring
        _ ≤ 2 * Δ * derivWidth π := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨hder, hlast⟩ := hπ
  obtain ⟨E, ⟨π', hd', hl', hw'⟩, hE⟩ := inv Φ S F hF Def hDef _ π hder hV hC ∅
    (mem_of_last hlast) (fun _ => false) (by rintro ⟨l, hl, _⟩; simp at hl)
  have hE0 : E = ∅ := by
    apply Finset.subset_empty.1
    simpa [vars', cl] using hE
  subst hE0
  have href : refWidth Φ ≤ 2 * Δ * derivWidth π := by
    refine le_trans (Nat.sInf_le ⟨π', ⟨hd', hl'⟩, rfl⟩) hw'
  have hpos : (0 : ℝ) < 2 * Δ := by
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  rw [div_le_iff₀ hpos]
  have := (Nat.cast_le (α := ℝ)).2 href
  push_cast at this
  linarith
