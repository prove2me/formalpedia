-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_8_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:22:20.950499+00:00
-- url     : https://prove2.me/submissions/3b379fc1-9a95-4aa0-a0b8-e280b089ce61

import Mathlib
import Theorems.hex_e4.hex_47.Thm_MultiplierAssoc206_Resolution_lemma_8_5
import Theorems.hex_0d.hex_89.Thm_MultiplierAssoc206_Resolution_lemma_7_6

open Classical

namespace MultiplierAssoc206.Resolution.R86

open MultiplierAssoc206.Resolution

section Generic

variable {α β : Type}

def evalS (a : β → Bool) (σ : Substitution α β) (x : α) : Bool :=
  match σ x with
  | Sum.inl c => c
  | Sum.inr m => decide (a m.1 = m.2)

theorem clauseSat_substLits (σ : Substitution α β) (a : β → Bool) (C : Clause α)
    (hC : ¬ C.TriviallyTrue σ) (h : ClauseSat (evalS a σ) C) :
    ClauseSat a (C.substLits σ) := by
  obtain ⟨l, hl, hs⟩ := h
  unfold LitSat evalS at hs
  cases hσ : σ l.1 with
  | inl c =>
    rw [hσ] at hs
    exfalso; apply hC; left
    refine ⟨l, hl, ?_⟩
    unfold Literal.subst; rw [hσ]; simp [hs]
  | inr m =>
    rw [hσ] at hs
    refine ⟨(m.1, if l.2 then m.2 else !m.2), ?_, ?_⟩
    · unfold Clause.substLits
      rw [Finset.mem_biUnion]
      refine ⟨l, hl, ?_⟩
      unfold Literal.subst; rw [hσ]; simp
    · unfold LitSat
      simp only
      cases h1 : l.2 <;> cases h2 : a m.1 <;> cases h3 : m.2 <;> simp_all

theorem evalS_restrict (ρ : Restriction α) (a : α → Bool) (ha : Extends a ρ) :
    evalS a ρ.toSubst = a := by
  funext x
  unfold evalS Restriction.toSubst
  cases h : ρ x with
  | some b => simp [ha x b h]
  | none => simp

theorem substLits_restrict_subset (ρ : Restriction α) (C : Clause α) :
    C.substLits ρ.toSubst ⊆ C := by
  intro m hm
  unfold Clause.substLits at hm
  rw [Finset.mem_biUnion] at hm
  obtain ⟨l, hl, hm⟩ := hm
  unfold Literal.subst Restriction.toSubst at hm
  cases h : ρ l.1 with
  | some b => rw [h] at hm; simp at hm
  | none =>
    rw [h] at hm
    simp at hm
    subst hm
    exact hl

theorem clauseSat_restrict (ρ : Restriction α) (a : α → Bool) (ha : Extends a ρ)
    (C : Clause α) (hC : ¬ C.TriviallyTrue ρ.toSubst) (h : ClauseSat a C) :
    ClauseSat a (C.substLits ρ.toSubst) := by
  apply clauseSat_substLits _ _ _ hC
  rw [evalS_restrict ρ a ha]; exact h

theorem mem_subst_iff (σ : Substitution α β) (Φ : CNF α) (C : Clause β) :
    C ∈ Φ.subst σ ↔ ∃ C0 ∈ Φ, ¬ C0.TriviallyTrue σ ∧ C0.substLits σ = C := by
  unfold CNF.subst
  simp [Finset.mem_image, Finset.mem_filter, and_assoc]

theorem restrict_sat_iff (ρ : Restriction α) (Φ : CNF α) (a : α → Bool) (ha : Extends a ρ) :
    (∀ C ∈ Φ.restrict ρ, ClauseSat a C) ↔ CNFSat a Φ := by
  constructor
  · intro h C0 hC0
    by_cases hT : C0.TriviallyTrue ρ.toSubst
    · rcases hT with ⟨l, hl, hs⟩ | ⟨x, h1, h2⟩
      · refine ⟨l, hl, ?_⟩
        unfold Literal.subst Restriction.toSubst at hs
        cases hρ : ρ l.1 with
        | some b =>
          rw [hρ] at hs; simp at hs
          unfold LitSat; rw [ha _ _ hρ]; exact hs
        | none => rw [hρ] at hs; simp at hs
      · have h1' := substLits_restrict_subset ρ C0 h1
        have h2' := substLits_restrict_subset ρ C0 h2
        cases hx : a x
        · exact ⟨_, h2', by unfold LitSat; simp [hx]⟩
        · exact ⟨_, h1', by unfold LitSat; simp [hx]⟩
    · have hm : C0.substLits ρ.toSubst ∈ Φ.restrict ρ := by
        unfold CNF.restrict; rw [mem_subst_iff]; exact ⟨C0, hC0, hT, rfl⟩
      obtain ⟨l, hl, hs⟩ := h _ hm
      exact ⟨l, substLits_restrict_subset ρ C0 hl, hs⟩
  · intro h C hC
    unfold CNF.restrict at hC
    rw [mem_subst_iff] at hC
    obtain ⟨C0, hC0, hT, rfl⟩ := hC
    exact clauseSat_restrict ρ a ha C0 hT (h C0 hC0)

theorem rename_sat_iff (f : α → β) (Φ : CNF α) (a : β → Bool) :
    CNFSat a (Φ.rename f) ↔ CNFSat (a ∘ f) Φ := by
  unfold CNFSat CNF.rename
  constructor
  · intro h C hC
    obtain ⟨l', hl', hs⟩ := h _ (Finset.mem_image_of_mem _ hC)
    rw [Finset.mem_image] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    exact ⟨l, hl, hs⟩
  · intro h C' hC'
    rw [Finset.mem_image] at hC'
    obtain ⟨C, hC, rfl⟩ := hC'
    obtain ⟨l, hl, hs⟩ := h C hC
    exact ⟨(f l.1, l.2), Finset.mem_image_of_mem _ hl, hs⟩

theorem eq_of_noDep {ι : Type} [Fintype ι] (F : (ι → Bool) → Bool) (a' : ι → Bool) :
    ∀ (k : ℕ) (a : ι → Bool), (Finset.univ.filter fun e => a e ≠ a' e).card = k →
      (∀ e, a e ≠ a' e → ∀ β : ι → Bool, F β = F (Function.update β e (!β e))) →
      F a = F a' := by
  intro k
  induction k with
  | zero =>
    intro a hk _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
    have : a = a' := funext fun e => by simpa using hk (Finset.mem_univ e)
    rw [this]
  | succ k ih =>
    intro a hk h
    obtain ⟨e, he⟩ : (Finset.univ.filter fun e => a e ≠ a' e).Nonempty := by
      rw [← Finset.card_pos, hk]; omega
    rw [Finset.mem_filter] at he
    rw [h e he.2 a]
    have hsub : (Finset.univ.filter fun x => Function.update a e (!a e) x ≠ a' x) =
        (Finset.univ.filter fun x => a x ≠ a' x).erase e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hx : x = e
      · subst hx; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and,
          iff_false]
        cases h1 : a x <;> cases h2 : a' x <;> simp_all
      · simp [hx]
    apply ih
    · rw [hsub, Finset.card_erase_of_mem (by simpa using he.2), hk]; rfl
    · intro x hx
      apply h x
      by_cases hxe : x = e
      · subst hxe; exact he.2
      · simpa [Function.update_of_ne hxe] using hx

theorem dec_self (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  by_cases h : b = true <;> simp [h]

theorem miter_sat {γ : Type} (a : γ → Bool) (e x y : γ) (h : a e = xor (a x) (a y)) :
    ∀ C ∈ ({{(e, false), (x, true), (y, true)}, {(e, false), (x, false), (y, false)},
      {(e, true), (x, false), (y, true)}, {(e, true), (x, true), (y, false)}} : CNF γ),
      ClauseSat a C := by
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
  · unfold ClauseSat LitSat
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    cases ha : a x <;> cases hb : a y <;> simp_all

end Generic

section Inst

variable (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
  {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀)

theorem extends_propagate (α : Edge E → Bool) :
    Extends (propagate Mul n M α) (rho Mul n M) := by
  intro q b h
  cases q with
  | x i =>
    simp only [rho] at h
    simp only [propagate, propX]
    exact Option.some.inj h
  | y i =>
    simp only [rho] at h
    split_ifs at h with h1
    cases h
    simp only [propagate, propY, dif_neg h1]
  | z i =>
    simp only [rho] at h
    simp only [propagate, propZ]
    exact Option.some.inj h
  | xy w => simp only [propagate, propXYWire, h]
  | yz w => simp only [propagate, propYZWire, h]
  | xy_z w => simp [rho] at h
  | x_yz w => simp [rho] at h
  | e i => simp only [propagate, h]

theorem mem_star_inr {v : V} {e : Edge E} : e ∈ star E (Sum.inr v) ↔ e.1.2 = v := by
  unfold star
  rw [Finset.mem_filter]
  simp [Incident]

theorem mem_star_inl {u : U} {e : Edge E} : e ∈ star E (Sum.inl u) ↔ e.1.1 = u := by
  unfold star
  rw [Finset.mem_filter]
  simp [Incident]

theorem graph_facts (m : ℕ) (hU : Fintype.card U = m + 1) (hV : Fintype.card V = m)
    (hE : NoIsolated E) (hn : n₀ ≤ n) :
    (∀ u e v, M.i u + M.j e + M.k v < n) ∧ g < n ∧
      (∀ v, ∃ e : Edge E, e.1.2 = v) ∧ (∀ u, ∃ e : Edge E, e.1.1 = u) := by
  have hv : ∀ v, ∃ e : Edge E, e.1.2 = v := by
    intro v; obtain ⟨e, he⟩ := hE (Sum.inr v); exact ⟨e, (mem_star_inr).1 he⟩
  have hu : ∀ u, ∃ e : Edge E, e.1.1 = u := by
    intro u; obtain ⟨e, he⟩ := hE (Sum.inl u); exact ⟨e, (mem_star_inl).1 he⟩
  have hb : ∀ u e v, M.i u + M.j e + M.k v < n := fun u e v =>
    lt_of_lt_of_le (M.lt_n₀ u e v) hn
  refine ⟨hb, ?_, hv, hu⟩
  have hU0 : Nonempty U := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨u0⟩ := hU0
  obtain ⟨e0, _⟩ := hu u0
  have hm : 1 ≤ m := by
    rw [← hV]; exact Fintype.card_pos_iff.mpr ⟨e0.1.2⟩
  obtain ⟨u1, u2, h12⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
  have hne : M.i u1 ≠ M.i u2 := fun h => h12 (M.i_inj h)
  have : ∃ u, g ≤ M.i u := by
    by_contra hc
    push Not at hc
    have z1 := Nat.eq_zero_of_dvd_of_lt (M.i_dvd u1) (hc u1)
    have z2 := Nat.eq_zero_of_dvd_of_lt (M.i_dvd u2) (hc u2)
    exact hne (z1.trans z2.symm)
  obtain ⟨u, hu'⟩ := this
  obtain ⟨e, _⟩ := hu u
  have := hb u e e.1.2
  omega

end Inst

end MultiplierAssoc206.Resolution.R86

namespace MultiplierAssoc206.Resolution.R86

open MultiplierAssoc206.Resolution

theorem agree (Mul : (n : ℕ) → MulEncoding n) (n : ℕ) {U V : Type} [Fintype U] [Fintype V]
    {E : Finset (U × V)} {g n₀ : ℕ} (M : IndexMaps E g n₀) (C : Clause (AVar Mul n))
    (α α' : Edge E → Bool)
    (h : ∀ e, α e ≠ α' e → (Sum.inr e.1.2 : U ⊕ V) ∉ supp Mul n M C ∨
      (Sum.inl e.1.1 : U ⊕ V) ∉ supp Mul n M C)
    (hs : ClauseSat (propagate Mul n M α') C) : ClauseSat (propagate Mul n M α) C := by
  obtain ⟨l, hl, hsl⟩ := hs
  refine ⟨l, hl, ?_⟩
  unfold LitSat at hsl ⊢
  rw [← hsl]
  have := eq_of_noDep (varFun Mul n M l.1) α' _ α rfl ?_
  · exact this
  intro e he β
  by_contra hne
  have hdep : DependsOnEdge (varFun Mul n M l.1) e := ⟨β, by convert hne using 3⟩
  have hin : ∀ w : U ⊕ V, e ∈ star E w → w ∈ supp Mul n M C := by
    intro w hw
    unfold supp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, l, hl, e, hw, hdep⟩
  rcases h e he with h1 | h1
  · exact h1 (hin _ ((mem_star_inr).2 rfl))
  · exact h1 (hin _ ((mem_star_inl).2 rfl))

end MultiplierAssoc206.Resolution.R86

open MultiplierAssoc206.Resolution MultiplierAssoc206.Resolution.R86 in
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul)
    (m : ℕ) {U V : Type} [Fintype U] [Fintype V] (hU : Fintype.card U = m + 1)
    (hV : Fintype.card V = m) (E : Finset (U × V)) (hE : NoIsolated E)
    {n₀ : ℕ} (M : IndexMaps E (stripWidth m) n₀) (n : ℕ) (hn : n₀ ≤ n) (C : Clause (AVar Mul n))
    (hC : C ∈ (Assoc Mul n).restrict (rho Mul n M)) (α : Edge E → Bool)
    (hα : ∀ w ∈ supp Mul n M C, ExactlyOneAt α w) :
    ClauseSat (propagate Mul n M α) C := by
  have hext := extends_propagate Mul n M α
  obtain ⟨hb, hgn, hv, hu⟩ := graph_facts n M m hU hV hE hn
  have hC' := hC
  unfold CNF.restrict at hC'
  rw [mem_subst_iff] at hC'
  obtain ⟨C0, hC0, hT, rfl⟩ := hC'
  have h85 := lemma_8_5 Mul hMul m hU hV E hE M n hn
  unfold Assoc at hC0
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_univ, true_and] at hC0
  rcases hC0 with ((((h1 | h2) | h3) | h4) | ⟨i, h5⟩) | h6
  · -- inner xy
    have hCmem : C0.substLits (rho Mul n M).toSubst ∈ (innerXY Mul n).restrict (rho Mul n M) := by
      unfold CNF.restrict; rw [mem_subst_iff]; exact ⟨C0, h1, hT, rfl⟩
    choose ch hch using hv
    set S := supp Mul n M (C0.substLits (rho Mul n M).toSubst) with hS
    let α' : Edge E → Bool := fun e =>
      if (Sum.inr e.1.2 : U ⊕ V) ∈ S then α e else decide (e = ch e.1.2)
    have hex1 : ∀ v, ExactlyOneAt α' (Sum.inr v) := by
      intro v
      unfold ExactlyOneAt
      by_cases hs : (Sum.inr v : U ⊕ V) ∈ S
      · have := hα _ hs
        unfold ExactlyOneAt at this
        rw [← this]
        congr 1
        apply Finset.filter_congr
        intro e he
        rw [mem_star_inr] at he
        simp only [α', he, if_pos hs]
      · have : ((star E (Sum.inr v)).filter fun e => α' e = true) = {ch v} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_star_inr, α']
          constructor
          · rintro ⟨he, h2⟩
            rw [he, if_neg hs] at h2
            simpa using h2
          · rintro rfl
            refine ⟨hch v, ?_⟩
            rw [hch v, if_neg hs]; simp
        rw [this, Finset.card_singleton]
    have hsat := (h85 α').1.2 hex1 _ hCmem
    refine agree Mul n M _ α α' ?_ hsat
    intro e hne
    left
    intro hs
    have hs' : _ ∈ S := hs
    apply hne
    simp only [α', if_pos hs']
  · -- inner yz
    have hCmem : C0.substLits (rho Mul n M).toSubst ∈ (innerYZ Mul n).restrict (rho Mul n M) := by
      unfold CNF.restrict; rw [mem_subst_iff]; exact ⟨C0, h2, hT, rfl⟩
    choose ch hch using hu
    set S := supp Mul n M (C0.substLits (rho Mul n M).toSubst) with hS
    let α' : Edge E → Bool := fun e =>
      if (Sum.inl e.1.1 : U ⊕ V) ∈ S then α e else decide (e = ch e.1.1)
    have hex1 : ∀ u, ExactlyOneAt α' (Sum.inl u) := by
      intro u
      unfold ExactlyOneAt
      by_cases hs : (Sum.inl u : U ⊕ V) ∈ S
      · have := hα _ hs
        unfold ExactlyOneAt at this
        rw [← this]
        congr 1
        apply Finset.filter_congr
        intro e he
        rw [mem_star_inl] at he
        simp only [α', he, if_pos hs]
      · have : ((star E (Sum.inl u)).filter fun e => α' e = true) = {ch u} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_star_inl, α']
          constructor
          · rintro ⟨he, h2⟩
            rw [he, if_neg hs] at h2
            simpa using h2
          · rintro rfl
            refine ⟨hch u, ?_⟩
            rw [hch u, if_neg hs]; simp
        rw [this, Finset.card_singleton]
    have hsat := (h85 α').2.2 hex1 _ hCmem
    refine agree Mul n M _ α α' ?_ hsat
    intro e hne
    right
    intro hs
    have hs' : _ ∈ S := hs
    apply hne
    simp only [α', if_pos hs']
  · -- outer (xy)z
    apply clauseSat_restrict _ _ hext _ hT
    unfold outerXYZ at h3
    rw [mem_subst_iff] at h3
    obtain ⟨D, hD, hTD, rfl⟩ := h3
    refine clauseSat_substLits _ _ _ hTD ?_
    refine ((hMul.1 (2 * n)).1 _).mpr ?_ D hD
    intro w
    simp only [evalS, Bool.decide_eq_true]
    simp only [propagate, propXYZWire]
    congr 1
    funext k
    unfold padInput
    split_ifs with hk
    · simp only [propagate]; exact (dec_self _).symm
    · rfl
  · -- outer x(yz)
    apply clauseSat_restrict _ _ hext _ hT
    unfold outerXYZ' at h4
    rw [mem_subst_iff] at h4
    obtain ⟨D, hD, hTD, rfl⟩ := h4
    refine clauseSat_substLits _ _ _ hTD ?_
    refine ((hMul.1 (2 * n)).1 _).mpr ?_ D hD
    intro w
    simp only [evalS, Bool.decide_eq_true]
    simp only [propagate, propXYZ'Wire]
    congr 1
    funext k
    unfold padInput
    split_ifs with hk
    · simp only [propagate]; exact (dec_self _).symm
    · rfl
  · -- miter
    apply clauseSat_restrict _ _ hext _ hT
    have hcase : propagate Mul n M α (AssocVar.e i) =
        xor (propagate Mul n M α (outXYZ Mul n i)) (propagate Mul n M α (outXYZ' Mul n i)) := by
      by_cases hiK : (i : ℕ) = M.K
      · have hK : M.K < 2 * (2 * n) := by have := i.2; omega
        have h76 := (lemma_7_6 Mul hMul m hU hV E hE M n hn).2.2 hK
          (fun k => propXYWire Mul n M α ((Mul n).out k))
          (fun k => if h : (k : ℕ) < n then propZ n M ⟨k, h⟩ else false)
          (fun k => if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false)
          (fun k => propYZWire Mul n M α ((Mul n).out k)) ?_ ?_
        · have hfin : (⟨(i : ℕ), by have := i.2; omega⟩ : Fin (2 * (2 * n))) = ⟨M.K, hK⟩ :=
            Fin.ext hiK
          have he : propagate Mul n M α (AssocVar.e i) = true := by
            simp [propagate, rho, hiK]
          rw [he]
          simp only [outXYZ, outXYZ', propagate, propXYZWire, propXYZ'Wire, hfin]
          revert h76
          cases (Mul (2 * n)).fn ((Mul (2 * n)).out ⟨M.K, hK⟩)
            (fun k => propXYWire Mul n M α ((Mul n).out k))
            (fun k => if h : (k : ℕ) < n then propZ n M ⟨k, h⟩ else false) <;>
          cases (Mul (2 * n)).fn ((Mul (2 * n)).out ⟨M.K, hK⟩)
            (fun k => if h : (k : ℕ) < n then propX n M ⟨k, h⟩ else false)
            (fun k => propYZWire Mul n M α ((Mul n).out k)) <;> simp
        · refine ⟨fun k b h => hext (AssocVar.xy ((Mul n).out k)) b h, ?_⟩
          intro k b h
          simp only [restrXYZ] at h
          split_ifs at h with hk
          · simp only [hk, dif_pos]; exact hext _ b h
          · cases h; simp [hk]
        · refine ⟨?_, fun k b h => hext (AssocVar.yz ((Mul n).out k)) b h⟩
          intro k b h
          simp only [restrXYZ'] at h
          split_ifs at h with hk
          · simp only [hk, dif_pos]; exact hext _ b h
          · cases h; simp [hk]
      · simp [propagate, rho, hiK, outXYZ, outXYZ']
    exact miter_sat _ _ _ _ hcase C0 h5
  · -- long miter clause
    apply clauseSat_restrict _ _ hext _ hT
    subst h6
    have hne : Nonempty U := by rw [← Fintype.card_pos_iff]; omega
    obtain ⟨e, -⟩ := hu (Classical.arbitrary U)
    have hK : M.K < 4 * n := by
      have := hb e.1.1 e e.1.2; rw [M.K_spec e] at this; omega
    refine ⟨(AssocVar.e ⟨M.K, hK⟩, true), ?_, ?_⟩
    · unfold longMiterClause
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · unfold LitSat
      simp [propagate, rho]
