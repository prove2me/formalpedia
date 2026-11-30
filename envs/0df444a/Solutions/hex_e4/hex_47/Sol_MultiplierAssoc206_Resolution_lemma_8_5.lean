-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:15:53.019221+00:00
-- url     : https://prove2.me/submissions/d05db7e9-a220-4234-9a6c-77e942c3f18c

import Mathlib
import Theorems.hex_ca.hex_95.Thm_MultiplierAssoc206_Resolution_lemma_7_5
import Theorems.hex_84.hex_af.Thm_MultiplierAssoc206_Resolution_observation_4_5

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

theorem eq_of_noDep {ι : Type} [Fintype ι] (F : (ι → Bool) → Bool)
    (h : ∀ e, ∀ β : ι → Bool, F β = F (Function.update β e (!β e))) :
    ∀ (k : ℕ) (a a' : ι → Bool), (Finset.univ.filter fun e => a e ≠ a' e).card = k →
      F a = F a' := by
  intro k
  induction k with
  | zero =>
    intro a a' hk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
    have : a = a' := funext fun e => by simpa using hk (Finset.mem_univ e)
    rw [this]
  | succ k ih =>
    intro a a' hk
    obtain ⟨e, he⟩ : (Finset.univ.filter fun e => a e ≠ a' e).Nonempty := by
      rw [← Finset.card_pos, hk]; omega
    rw [Finset.mem_filter] at he
    rw [h e a]
    apply ih
    have hsub : (Finset.univ.filter fun x => Function.update a e (!a e) x ≠ a' x) =
        (Finset.univ.filter fun x => a x ≠ a' x).erase e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hx : x = e
      · subst hx; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and,
          iff_false]
        cases h1 : a x <;> cases h2 : a' x <;> simp_all
      · simp [hx]
    rw [hsub, Finset.card_erase_of_mem (by simpa using he.2), hk]; rfl

end Generic

section Mult

variable {n : ℕ}

theorem bitsVal_single (a : ℕ) (ha : a < n) :
    bitsVal (fun i : Fin n => decide ((i : ℕ) = a)) = 2 ^ a := by
  unfold bitsVal
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem out_inj (Mn : MulEncoding n) (hex : Mn.IsExact) : Function.Injective Mn.out := by
  have key : ∀ c c' : Fin (2 * n), c < c' → Mn.out c = Mn.out c' → False := by
    intro c c' hlt h
    have hlt' := Fin.lt_def.mp hlt
    have hc' := c'.2
    have ha : min (c : ℕ) (n - 1) < n := by omega
    have hb : (c : ℕ) - min (c : ℕ) (n - 1) < n := by omega
    have h1 := hex.2 (fun i => decide ((i : ℕ) = min (c : ℕ) (n - 1)))
      (fun i => decide ((i : ℕ) = (c : ℕ) - min (c : ℕ) (n - 1))) c
    have h2 := hex.2 (fun i => decide ((i : ℕ) = min (c : ℕ) (n - 1)))
      (fun i => decide ((i : ℕ) = (c : ℕ) - min (c : ℕ) (n - 1))) c'
    rw [bitsVal_single _ ha, bitsVal_single _ hb, ← pow_add,
      show min (c : ℕ) (n - 1) + ((c : ℕ) - min (c : ℕ) (n - 1)) = c by omega] at h1 h2
    rw [h] at h1
    rw [h1, Nat.testBit_two_pow, Nat.testBit_two_pow] at h2
    simp at h2
    omega
  intro c c' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key c c' hlt h
  · exact key c' c hlt h.symm

theorem colCount_le_free (r : InputRestr n) (X Y : Fin n → Bool) (hc : ConsistentInputs r X Y)
    (c : ℕ) : columnCount X Y c ≤ (freeInColumn r c).card := by
  unfold columnCount freeInColumn
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine ⟨?_, hp.1⟩
  intro hf
  rcases hf with hf | hf
  · have := hc.1 _ _ hf; simp [partialProduct, this] at hp
  · have := hc.2 _ _ hf; simp [partialProduct, this] at hp

theorem testBit_small (x t : ℕ) (hx : x < 2 ^ t) : x.testBit t = false :=
  Nat.testBit_eq_false_of_lt hx

theorem core (Mn : MulEncoding n) (hex : Mn.IsExact) (g : ℕ) (hg : 1 ≤ g)
    (r : InputRestr n) (hr : IsGSparse g r) (X Y : Fin n → Bool) (hc : ConsistentInputs r X Y)
    {W : Type} (col : W → ℕ) (NI : ℕ → Prop) (cnt : W → ℕ)
    (hcol : ∀ w, g ∣ col w) (hcolb : ∀ w, col w + g ≤ 2 * n)
    (hcnt : ∀ w, columnCount X Y (col w) = cnt w)
    (h1 : ∀ c, g ∣ c → (∀ w, c ≠ col w) → (freeInColumn r c).card ≤ 1)
    (h0 : ∀ c, (∀ w, c ≠ col w) → ¬ NI c → columnCount X Y c = 0)
    (ρc : ℕ → Option Bool)
    (hρ1 : ∀ c, (∃ w, col w = c) → ρc c = some true)
    (hρ2 : ∀ c, ¬ (∃ w, col w = c) → (∃ w, col w < c ∧ c < col w + g) → ρc c = some false)
    (hρ3 : ∀ c b, ρc c = some b → ¬ (∃ w, col w = c) →
      ¬ (∃ w, col w < c ∧ c < col w + g) → b = false ∧ ¬ NI c) :
    (∀ (c : Fin (2 * n)) (b : Bool), ρc c = some b → Mn.fn (Mn.out c) X Y = b) ↔
      ∀ w, cnt w = 1 := by
  have obs : ∀ (q t : ℕ) (ht : t < g) (hk : q * g + t < 2 * n),
      Mn.fn (Mn.out ⟨q * g + t, hk⟩) X Y = Nat.testBit (columnCount X Y (q * g)) t :=
    fun q t ht hk => observation_4_5 Mn hex g hg r hr X Y hc q t ht hk
  have cntlt : ∀ w, cnt w < 2 ^ g := by
    intro w; rw [← hcnt]
    calc columnCount X Y (col w) ≤ (freeInColumn r (col w)).card := colCount_le_free r X Y hc _
      _ < 2 ^ (g - 1) := hr.2 _ (hcol w)
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have one_bit : ∀ t, 1 ≤ t → Nat.testBit 1 t = false := fun t ht =>
    testBit_small 1 t (Nat.one_lt_two_pow (by omega))
  have le1_bit : ∀ x t, x ≤ 1 → 1 ≤ t → Nat.testBit x t = false := fun x t hx ht =>
    testBit_small x t (lt_of_le_of_lt hx (Nat.one_lt_two_pow (by omega)))
  constructor
  · intro H w
    obtain ⟨q, hq⟩ := hcol w
    have hq' : col w = q * g := by rw [hq, mul_comm]
    have hb := hcolb w
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases htg : t < g
    · have hk : q * g + t < 2 * n := by omega
      have e0 := obs q t htg hk
      have e2 : (columnCount X Y (q * g)).testBit t = (cnt w).testBit t := by rw [← hq', hcnt w]
      have e := e0.trans e2
      by_cases ht0 : t = 0
      · subst ht0
        have := H ⟨q * g + 0, hk⟩ true (hρ1 _ ⟨w, by simp [hq']⟩)
        rw [e] at this; rw [this]; rfl
      · have hnot : ¬ ∃ w', col w' = q * g + t := by
          rintro ⟨w', hw'⟩
          have h3 := hcol w'
          rw [hw'] at h3
          have : g ∣ t := (Nat.dvd_add_right (dvd_mul_left g q)).mp h3
          exact ht0 (Nat.eq_zero_of_dvd_of_lt this htg)
        have := H ⟨q * g + t, hk⟩ false (hρ2 _ hnot ⟨w, by simp; omega, by simp; omega⟩)
        rw [e] at this; rw [this, one_bit t (by omega)]
    · rw [testBit_small _ _ (lt_of_lt_of_le (cntlt w) (Nat.pow_le_pow_right (by norm_num)
        (by omega))), one_bit t (by omega)]
  · intro H c b hb
    have hct : (c : ℕ) = (c : ℕ) / g * g + (c : ℕ) % g := (Nat.div_add_mod' _ _).symm
    have ht : (c : ℕ) % g < g := Nat.mod_lt _ (by omega)
    have hk : (c : ℕ) / g * g + (c : ℕ) % g < 2 * n := by rw [← hct]; exact c.2
    have hceq : c = ⟨(c : ℕ) / g * g + (c : ℕ) % g, hk⟩ := Fin.ext hct
    have e := obs _ _ ht hk
    rw [← hceq] at e
    rw [e]
    generalize hq : (c : ℕ) / g = q at hct hk e
    generalize htt : (c : ℕ) % g = t at hct hk e ht
    by_cases b1 : ∃ w, col w = c
    · rw [hρ1 _ b1] at hb; cases hb
      obtain ⟨w, hw⟩ := b1
      have ht0 : t = 0 := by
        have := hcol w; rw [hw] at this
        rw [← htt]; exact Nat.mod_eq_zero_of_dvd this
      have hqg : q * g = col w := by omega
      rw [hqg, hcnt, H w, ht0]; rfl
    · by_cases b2 : ∃ w, col w < c ∧ c < col w + g
      · rw [hρ2 _ b1 b2] at hb; cases hb
        obtain ⟨w, hw1, hw2⟩ := b2
        obtain ⟨q', hq'⟩ := hcol w
        have hqq : q = q' := by
          rw [← hq]
          apply Nat.div_eq_of_lt_le
          · have : q' * g = g * q' := mul_comm _ _
            omega
          · have : (q' + 1) * g = g * q' + g := by ring
            omega
        have hqg : q * g = col w := by rw [hqq, hq', mul_comm]
        rw [hqg, hcnt, H w, one_bit t (by omega)]
      · obtain ⟨hbf, hNI⟩ := hρ3 _ _ hb b1 b2
        subst hbf
        have hnb : ∀ w, q * g ≠ col w := by
          intro w hw
          by_cases ht0 : t = 0
          · exact b1 ⟨w, by omega⟩
          · exact b2 ⟨w, by omega, by omega⟩
        by_cases ht0 : t = 0
        · have hcq : (c : ℕ) = q * g := by omega
          rw [show q * g = (c : ℕ) by omega, h0 c (by rw [hcq]; exact hnb) hNI, ht0]; rfl
        · apply le1_bit _ _ _ (by omega)
          calc columnCount X Y (q * g) ≤ (freeInColumn r (q * g)).card :=
                colCount_le_free r X Y hc _
            _ ≤ 1 := h1 _ (dvd_mul_left g q) hnb

end Mult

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

theorem propX_true (i : Fin n) : propX n M i = true ↔ ∃ u, M.i u = (i : ℕ) := by
  simp [propX]

theorem propZ_true (i : Fin n) : propZ n M i = true ↔ ∃ v, M.k v = (i : ℕ) := by
  simp [propZ]

theorem propY_j (α : Edge E → Bool) (e : Edge E) (h : M.j e < n) :
    propY n M α ⟨M.j e, h⟩ = α e := by
  unfold propY
  rw [dif_pos ⟨e, rfl⟩]
  congr 1
  exact M.j_inj (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', M.j e' = ((⟨M.j e, h⟩ : Fin n) : ℕ)))

theorem propY_true (α : Edge E → Bool) (i : Fin n) (h : propY n M α i = true) :
    ∃ e, M.j e = (i : ℕ) ∧ α e = true := by
  unfold propY at h
  split_ifs at h with h1
  · exact ⟨_, Classical.choose_spec h1, h⟩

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

theorem xy_wires_iff (hex : (Mul n).IsExact) (α : Edge E → Bool) :
    (∀ w, propXYWire Mul n M α w = (Mul n).fn w (propX n M) (propY n M α)) ↔
      ∀ (c : Fin (2 * n)) (b : Bool), rhoInnerXY M (c : ℕ) = some b →
        (Mul n).fn ((Mul n).out c) (propX n M) (propY n M α) = b := by
  constructor
  · intro H c b hb
    have hw := H ((Mul n).out c)
    have hr : rho Mul n M (.xy ((Mul n).out c)) = some b := by
      have hex' : ∃ c' : Fin (2 * n), (Mul n).out c' = (Mul n).out c := ⟨c, rfl⟩
      simp only [rho]
      rw [dif_pos hex']
      have : Classical.choose hex' = c := out_inj (Mul n) hex (Classical.choose_spec hex')
      rw [this]; exact hb
    unfold propXYWire at hw
    rw [hr] at hw
    exact hw.symm
  · intro H w
    unfold propXYWire
    cases hr : rho Mul n M (.xy w) with
    | none => rfl
    | some b =>
      simp only
      simp only [rho] at hr
      split_ifs at hr with h
      have := H (Classical.choose h) b hr
      rw [Classical.choose_spec h] at this
      exact this.symm

theorem yz_wires_iff (hex : (Mul n).IsExact) (α : Edge E → Bool) :
    (∀ w, propYZWire Mul n M α w = (Mul n).fn w (propY n M α) (propZ n M)) ↔
      ∀ (c : Fin (2 * n)) (b : Bool), rhoInnerYZ M (c : ℕ) = some b →
        (Mul n).fn ((Mul n).out c) (propY n M α) (propZ n M) = b := by
  constructor
  · intro H c b hb
    have hw := H ((Mul n).out c)
    have hr : rho Mul n M (.yz ((Mul n).out c)) = some b := by
      have hex' : ∃ c' : Fin (2 * n), (Mul n).out c' = (Mul n).out c := ⟨c, rfl⟩
      simp only [rho]
      rw [dif_pos hex']
      have : Classical.choose hex' = c := out_inj (Mul n) hex (Classical.choose_spec hex')
      rw [this]; exact hb
    unfold propYZWire at hw
    rw [hr] at hw
    exact hw.symm
  · intro H w
    unfold propYZWire
    cases hr : rho Mul n M (.yz w) with
    | none => rfl
    | some b =>
      simp only
      simp only [rho] at hr
      split_ifs at hr with h
      have := H (Classical.choose h) b hr
      rw [Classical.choose_spec h] at this
      exact this.symm

theorem cnt_xy (m : ℕ) (hU : Fintype.card U = m + 1) (hV : Fintype.card V = m)
    (hE : NoIsolated E) (hn : n₀ ≤ n) (α : Edge E → Bool) (v : V) :
    columnCount (propX n M) (propY n M α) (M.cxy v) =
      ((star E (Sum.inr v)).filter fun e => α e = true).card := by
  obtain ⟨hb, _, hv, _⟩ := graph_facts n M m hU hV hE hn
  have bi : ∀ e : Edge E, M.i e.1.1 < n := fun e => by have := hb e.1.1 e e.1.2; omega
  have bj : ∀ e : Edge E, M.j e < n := fun e => by have := hb e.1.1 e e.1.2; omega
  unfold columnCount
  symm
  apply Finset.card_nbij (fun e => ((⟨M.i e.1.1, bi e⟩ : Fin n), (⟨M.j e, bj e⟩ : Fin n)))
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    rw [mem_star_inr] at he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [M.xy_common e, he.1]
    · unfold partialProduct
      rw [propY_j n M α e (bj e), he.2]
      simp [propX_true]
  · intro e he e' he' h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact M.j_inj h.2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨hsum, hpp⟩ := hp
    unfold partialProduct at hpp
    rw [Bool.and_eq_true] at hpp
    obtain ⟨u, hu⟩ := (propX_true n M _).1 hpp.1
    obtain ⟨e, he, hαe⟩ := propY_true n M α _ hpp.2
    have hcol : M.i u + M.j e = M.cxy v := by rw [hu, he]; exact hsum
    have hue : u = e.1.1 := by
      by_contra hne
      obtain ⟨e', he'⟩ := hv v
      have h1 := M.xy_own u e hne e'.1.1 e'
      have h2 : M.i e'.1.1 + M.j e' = M.i u + M.j e := by rw [M.xy_common e', he', hcol]
      by_cases hpe : (e'.1.1, e') = (u, e)
      · simp only [Prod.mk.injEq] at hpe
        exact hne (hpe.1 ▸ hpe.2 ▸ rfl)
      · exact h1 hpe h2
    have hev : e.1.2 = v := by
      apply M.cxy_inj
      rw [← M.xy_common e, ← hue, hcol]
    refine ⟨e, ?_, ?_⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨(mem_star_inr).2 hev, hαe⟩
    · ext
      · simp [← hue, hu]
      · simp [he]

theorem cnt_yz (m : ℕ) (hU : Fintype.card U = m + 1) (hV : Fintype.card V = m)
    (hE : NoIsolated E) (hn : n₀ ≤ n) (α : Edge E → Bool) (u : U) :
    columnCount (propY n M α) (propZ n M) (M.cyz u) =
      ((star E (Sum.inl u)).filter fun e => α e = true).card := by
  obtain ⟨hb, _, _, hu⟩ := graph_facts n M m hU hV hE hn
  have bk : ∀ e : Edge E, M.k e.1.2 < n := fun e => by have := hb e.1.1 e e.1.2; omega
  have bj : ∀ e : Edge E, M.j e < n := fun e => by have := hb e.1.1 e e.1.2; omega
  unfold columnCount
  symm
  apply Finset.card_nbij (fun e => ((⟨M.j e, bj e⟩ : Fin n), (⟨M.k e.1.2, bk e⟩ : Fin n)))
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    rw [mem_star_inl] at he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [M.yz_common e, he.1]
    · unfold partialProduct
      rw [propY_j n M α e (bj e), he.2]
      simp [propZ_true]
  · intro e he e' he' h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact M.j_inj h.1
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨hsum, hpp⟩ := hp
    unfold partialProduct at hpp
    rw [Bool.and_eq_true] at hpp
    obtain ⟨e, he, hαe⟩ := propY_true n M α _ hpp.1
    obtain ⟨v, hv⟩ := (propZ_true n M _).1 hpp.2
    have hcol : M.j e + M.k v = M.cyz u := by rw [hv, he]; exact hsum
    have hve : v = e.1.2 := by
      by_contra hne
      obtain ⟨e', he'⟩ := hu u
      have h1 := M.yz_own e v hne e' e'.1.2
      have h2 : M.j e' + M.k e'.1.2 = M.j e + M.k v := by rw [M.yz_common e', he', hcol]
      by_cases hpe : (e', e'.1.2) = (e, v)
      · simp only [Prod.mk.injEq] at hpe
        exact hne (hpe.1 ▸ hpe.2 ▸ rfl)
      · exact h1 hpe h2
    have heu : e.1.1 = u := by
      apply M.cyz_inj
      rw [← M.yz_common e, ← hve, hcol]
    refine ⟨e, ?_, ?_⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨(mem_star_inl).2 heu, hαe⟩
    · ext
      · simp [he]
      · simp [← hve, hv]

theorem h0_xy (α : Edge E → Bool) (c : ℕ) (hc : ∀ v, c ≠ M.cxy v)
    (hNI : ¬ ∃ (u : U) (e : Edge E), u ≠ e.1.1 ∧ M.i u + M.j e = c) :
    columnCount (propX n M) (propY n M α) c = 0 := by
  unfold columnCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p1, p2⟩ - ⟨hsum, hpp⟩
  unfold partialProduct at hpp
  rw [Bool.and_eq_true] at hpp
  obtain ⟨u, hu⟩ := (propX_true n M _).1 hpp.1
  obtain ⟨e, he, -⟩ := propY_true n M α _ hpp.2
  by_cases hue : u = e.1.1
  · apply hc e.1.2
    rw [← M.xy_common e, ← hue, hu, he]; exact hsum.symm
  · exact hNI ⟨u, e, hue, by rw [hu, he]; exact hsum⟩

theorem h0_yz (α : Edge E → Bool) (c : ℕ) (hc : ∀ u, c ≠ M.cyz u)
    (hNI : ¬ ∃ (e : Edge E) (v : V), v ≠ e.1.2 ∧ M.j e + M.k v = c) :
    columnCount (propY n M α) (propZ n M) c = 0 := by
  unfold columnCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p1, p2⟩ - ⟨hsum, hpp⟩
  unfold partialProduct at hpp
  rw [Bool.and_eq_true] at hpp
  obtain ⟨e, he, -⟩ := propY_true n M α _ hpp.1
  obtain ⟨v, hv⟩ := (propZ_true n M _).1 hpp.2
  by_cases hve : v = e.1.2
  · apply hc e.1.1
    rw [← M.yz_common e, ← hve, hv, he]; exact hsum.symm
  · exact hNI ⟨e, v, hve, by rw [hv, he]; exact hsum⟩

end Inst

end MultiplierAssoc206.Resolution.R86

open MultiplierAssoc206.Resolution MultiplierAssoc206.Resolution.R86 in
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul)
    (m : ℕ) {U V : Type} [Fintype U] [Fintype V] (hU : Fintype.card U = m + 1)
    (hV : Fintype.card V = m) (E : Finset (U × V)) (hE : NoIsolated E)
    {n₀ : ℕ} (M : IndexMaps E (stripWidth m) n₀) (n : ℕ) (hn : n₀ ≤ n) (α : Edge E → Bool) :
    ((∀ C ∈ (innerXY Mul n).restrict (rho Mul n M), ClauseSat (propagate Mul n M α) C) ↔
      ∀ v : V, ExactlyOneAt α (Sum.inr v)) ∧
    ((∀ C ∈ (innerYZ Mul n).restrict (rho Mul n M), ClauseSat (propagate Mul n M α) C) ↔
      ∀ u : U, ExactlyOneAt α (Sum.inl u)) := by
  have hex := hMul.1 n
  have hg : 1 ≤ stripWidth m := by unfold stripWidth; omega
  obtain ⟨hb, hgn, hv, hu⟩ := graph_facts n M m hU hV hE hn
  obtain ⟨⟨-, -, -, h1xy⟩, ⟨-, -, -, h1yz⟩, ⟨hsXY, hsYZ, -, -⟩⟩ :=
    lemma_7_5 Mul hMul m hU hV E hE M n hn
  have hext := extends_propagate Mul n M α
  constructor
  · rw [restrict_sat_iff _ _ _ hext]
    unfold innerXY
    rw [rename_sat_iff, hex.1]
    change (∀ w, propXYWire Mul n M α w = (Mul n).fn w (propX n M) (propY n M α)) ↔ _
    rw [xy_wires_iff Mul n M hex α]
    refine core (Mul n) hex _ hg _ hsXY _ _
      ⟨fun i b h => hext (.x i) b h, fun i b h => hext (.y i) b h⟩ M.cxy
      (fun c => ∃ (u : U) (e : Edge E), u ≠ e.1.1 ∧ M.i u + M.j e = c)
      (fun v => ((star E (Sum.inr v)).filter fun e => α e = true).card) ?_ ?_
      (cnt_xy n M m hU hV hE hn α) h1xy (h0_xy n M α) _ ?_ ?_ ?_
    · intro v; obtain ⟨e, he⟩ := hv v
      rw [← he, ← M.xy_common e]; exact dvd_add (M.i_dvd _) (M.j_dvd _)
    · intro v; obtain ⟨e, he⟩ := hv v
      rw [← he, ← M.xy_common e]; have := hb e.1.1 e e.1.2; omega
    · intro c h; unfold rhoInnerXY; rw [if_pos h]
    · intro c h1 h2; unfold rhoInnerXY; rw [if_neg h1, if_pos h2]
    · intro c b hb h1 h2
      unfold rhoInnerXY at hb
      rw [if_neg h1, if_neg h2] at hb
      by_cases h3 : ∃ (u : U) (e : Edge E), u ≠ e.1.1 ∧ M.i u + M.j e = c
      · rw [if_pos h3] at hb; cases hb
      · rw [if_neg h3] at hb; cases hb; exact ⟨rfl, h3⟩
  · rw [restrict_sat_iff _ _ _ hext]
    unfold innerYZ
    rw [rename_sat_iff, hex.1]
    change (∀ w, propYZWire Mul n M α w = (Mul n).fn w (propY n M α) (propZ n M)) ↔ _
    rw [yz_wires_iff Mul n M hex α]
    refine core (Mul n) hex _ hg _ hsYZ _ _
      ⟨fun i b h => hext (.y i) b h, fun i b h => hext (.z i) b h⟩ M.cyz
      (fun c => ∃ (e : Edge E) (v : V), v ≠ e.1.2 ∧ M.j e + M.k v = c)
      (fun u => ((star E (Sum.inl u)).filter fun e => α e = true).card) ?_ ?_
      (cnt_yz n M m hU hV hE hn α) h1yz (h0_yz n M α) _ ?_ ?_ ?_
    · intro u; obtain ⟨e, he⟩ := hu u
      rw [← he, ← M.yz_common e]; exact dvd_add (M.j_dvd _) (M.k_dvd _)
    · intro u; obtain ⟨e, he⟩ := hu u
      rw [← he, ← M.yz_common e]; have := hb e.1.1 e e.1.2; omega
    · intro c h; unfold rhoInnerYZ; rw [if_pos h]
    · intro c h1 h2; unfold rhoInnerYZ; rw [if_neg h1, if_pos h2]
    · intro c b hb h1 h2
      unfold rhoInnerYZ at hb
      rw [if_neg h1, if_neg h2] at hb
      by_cases h3 : ∃ (e : Edge E) (v : V), v ≠ e.1.2 ∧ M.j e + M.k v = c
      · rw [if_pos h3] at hb; cases hb
      · rw [if_neg h3] at hb; cases hb; exact ⟨rfl, h3⟩
