-- Prove2me | solution 1 for OneBitRenyi.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:30:10.821213+00:00
-- url     : https://prove2.me/submissions/ea8156e8-6f72-477d-8927-ee0d0deb3ed9

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient

open OneBitRenyi

namespace L44

variable {d : ℕ}

/-- The letter `g_i^{±1}` of the free group. -/
def lt (a : Fin d × Bool) : FreeGroup (Fin d) := FreeGroup.mk [a]

lemma toWord_lt (a : Fin d × Bool) : (lt a).toWord = [a] := by
  simp [lt, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

lemma lt_ne_one (a : Fin d × Bool) : lt a ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  simp [toWord_lt] at this

lemma lt_inv (a : Fin d × Bool) : (lt a)⁻¹ = lt (a.1, !a.2) := by
  simp [lt, FreeGroup.inv_mk, FreeGroup.invRev]

lemma lt_inj {a c : Fin d × Bool} : lt a = lt c ↔ a = c := by
  constructor
  · intro h
    have := congrArg FreeGroup.toWord h
    simpa [toWord_lt] using this
  · intro h; rw [h]

lemma toWord_w (a c : Fin d × Bool) :
    ((lt a)⁻¹ * lt c).toWord = if a = c then [] else [(a.1, !a.2), c] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv, toWord_lt, toWord_lt]
  simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, FreeGroup.reduce.cons, FreeGroup.reduce_nil]
  by_cases h : a = c
  · subst h; simp
  · have h' : ¬ (a.1 = c.1 ∧ (!a.2) = !c.2) := fun h' => h (Prod.ext h'.1 (by simpa using h'.2))
    simp only [h', if_false, h]

lemma w_eq_one (a c : Fin d × Bool) : (lt a)⁻¹ * lt c = 1 ↔ a = c := by
  rw [inv_mul_eq_one, lt_inj]

lemma w_inj {a c a' c' : Fin d × Bool} (h : a ≠ c) (h' : a' ≠ c')
    (he : (lt a)⁻¹ * lt c = (lt a')⁻¹ * lt c') : a = a' ∧ c = c' := by
  have := congrArg FreeGroup.toWord he
  rw [toWord_w, toWord_w, if_neg h, if_neg h'] at this
  simp only [List.cons.injEq, Prod.mk.injEq, Bool.not_inj_iff, and_true] at this
  exact ⟨Prod.ext this.1.1 this.1.2, this.2⟩

variable {r : ℕ}

/-- The inverse branch `(j, i, ε) ↦ (j, i, ¬ε)`. -/
def flipB (b : Branch r d) : Branch r d := (b.1, b.2.1, !b.2.2)

lemma branch_eq (b : Branch r d) : branch b = Pi.mulSingle b.1 (lt b.2) := by
  obtain ⟨j, i, ε⟩ := b
  cases ε
  · simp [branch, gen, lt, FreeGroup.of, ← Pi.mulSingle_inv, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp [branch, gen, lt, FreeGroup.of]

lemma branch_apply (b : Branch r d) (k : Fin r) : branch b k = if k = b.1 then lt b.2 else 1 := by
  rw [branch_eq, Pi.mulSingle_apply]

lemma branch_inv (b : Branch r d) : (branch b)⁻¹ = branch (flipB b) := by
  rw [branch_eq, branch_eq, ← Pi.mulSingle_inv, lt_inv]
  rfl

lemma branch_inj : Function.Injective (branch (r := r) (d := d)) := by
  intro b c h
  have h1 := congrFun h b.1
  rw [branch_apply, branch_apply, if_pos rfl] at h1
  by_cases hc : b.1 = c.1
  · rw [if_pos hc] at h1
    exact Prod.ext hc (lt_inj.mp h1)
  · rw [if_neg hc] at h1
    exact absurd h1 (lt_ne_one _)

lemma mu_apply (b c : Branch r d) (k : Fin r) :
    mu (branch b, branch c) k =
      (if k = b.1 then (lt b.2)⁻¹ else 1) * (if k = c.1 then lt c.2 else 1) := by
  simp only [mu, Pi.mul_apply, Pi.inv_apply, branch_apply]
  split_ifs <;> simp

lemma mu_eq_one (b c : Branch r d) : mu (branch b, branch c) = 1 ↔ b = c := by
  simp only [mu, inv_mul_eq_one, branch_inj.eq_iff]

/-- Same-factor fibres are singletons. -/
lemma same_fib {b c b' c' : Branch r d} (hbc1 : b.1 = c.1) (hbc : b ≠ c)
    (h : mu (branch b', branch c') = mu (branch b, branch c)) : b' = b ∧ c' = c := by
  obtain ⟨j, a⟩ := b
  obtain ⟨l, e⟩ := c
  obtain ⟨j', a'⟩ := b'
  obtain ⟨l', e'⟩ := c'
  simp only at hbc1
  subst hbc1
  have hae : a ≠ e := fun h2 => hbc (by rw [h2])
  have hk : ∀ k, (if k = j' then (lt a')⁻¹ else 1) * (if k = l' then lt e' else 1) =
      (if k = j then (lt a)⁻¹ else 1) * (if k = j then lt e else 1) := by
    intro k
    have := congrFun h k
    rwa [mu_apply, mu_apply] at this
  have hw : (lt a)⁻¹ * lt e ≠ 1 := by rw [Ne, w_eq_one]; exact hae
  by_cases h1 : j' = l'
  · subst h1
    by_cases hj : j' = j
    · subst hj
      have := hk j'
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl] at this
      by_cases hae' : a' = e'
      · rw [hae', inv_mul_cancel] at this
        exact absurd this.symm hw
      · obtain ⟨h3, h4⟩ := w_inj hae' hae this
        rw [h3, h4]
        exact ⟨rfl, rfl⟩
    · have := hk j
      simp only [if_pos rfl, if_neg (Ne.symm hj), mul_one] at this
      exact absurd this.symm hw
  · have := hk j'
    simp only [if_pos rfl, if_neg h1, mul_one] at this
    by_cases hj : j' = j
    · subst hj
      have := hk l'
      simp only [if_pos rfl, if_neg (Ne.symm h1), one_mul] at this
      exact absurd this (lt_ne_one _)
    · simp only [if_neg hj, mul_one] at this
      exact absurd this (inv_ne_one.mpr (lt_ne_one _))

/-- Mixed fibres have two elements. -/
lemma mixed_fib {b c b' c' : Branch r d} (hbc1 : b.1 ≠ c.1)
    (h : mu (branch b', branch c') = mu (branch b, branch c)) :
    (b' = b ∧ c' = c) ∨ (b' = flipB c ∧ c' = flipB b) := by
  obtain ⟨j, a⟩ := b
  obtain ⟨l, e⟩ := c
  obtain ⟨j', a'⟩ := b'
  obtain ⟨l', e'⟩ := c'
  simp only at hbc1
  have hk : ∀ k, (if k = j' then (lt a')⁻¹ else 1) * (if k = l' then lt e' else 1) =
      (if k = j then (lt a)⁻¹ else 1) * (if k = l then lt e else 1) := by
    intro k
    have := congrFun h k
    rwa [mu_apply, mu_apply] at this
  have hinv : ∀ x : Fin d × Bool, (lt x)⁻¹ ≠ 1 := fun x => inv_ne_one.mpr (lt_ne_one _)
  by_cases h1 : j' = l'
  · subst h1
    exfalso
    have hj := hk j
    have hl := hk l
    rw [if_pos rfl, if_neg hbc1, mul_one] at hj
    rw [if_neg (Ne.symm hbc1), if_pos rfl, one_mul] at hl
    by_cases hjj : j = j'
    · have hlj : l ≠ j' := fun h => hbc1 (hjj.trans h.symm)
      rw [if_neg hlj, if_neg hlj, one_mul] at hl
      exact lt_ne_one _ hl.symm
    · rw [if_neg hjj, if_neg hjj, one_mul] at hj
      exact hinv a hj.symm
  · have hj' := hk j'
    have hl' := hk l'
    rw [if_pos rfl, if_neg h1, mul_one] at hj'
    rw [if_neg (Ne.symm h1), if_pos rfl, one_mul] at hl'
    by_cases hjj : j' = j
    · have hjl : ¬ j' = l := fun h => hbc1 (hjj.symm.trans h)
      rw [if_pos hjj, if_neg hjl, mul_one, inv_inj, lt_inj] at hj'
      have hlj : ¬ l' = j := fun h => h1 (hjj.trans h.symm)
      rw [if_neg hlj, one_mul] at hl'
      by_cases hll : l' = l
      · rw [if_pos hll, lt_inj] at hl'
        left
        rw [hjj, hj', hll, hl']
        exact ⟨rfl, rfl⟩
      · rw [if_neg hll] at hl'
        exact absurd hl' (lt_ne_one _)
    · rw [if_neg hjj, one_mul] at hj'
      by_cases hjl : j' = l
      · rw [if_pos hjl] at hj'
        have hl2 : ¬ l' = l := fun h => h1 (hjl.trans h.symm)
        rw [if_neg hl2, mul_one] at hl'
        by_cases hlj : l' = j
        · rw [if_pos hlj] at hl'
          right
          rw [lt_inv] at hl'
          rw [inv_eq_iff_eq_inv, lt_inv] at hj'
          rw [lt_inj] at hj' hl'
          rw [hjl, hj', hlj, hl']
          exact ⟨rfl, rfl⟩
        · rw [if_neg hlj] at hl'
          exact absurd hl' (lt_ne_one _)
      · rw [if_neg hjl] at hj'
        exact absurd hj' (hinv a')

lemma mem_S {s : G r d} : s ∈ S r d ↔ ∃ b, branch b = s := by
  simp [S]

lemma mem_Sfac {j : Fin r} {s : G r d} : s ∈ Sfac r d j ↔ ∃ b, b.1 = j ∧ branch b = s := by
  simp [Sfac]

lemma Sfac_sub (j : Fin r) : Sfac r d j ⊆ S r d := by
  intro s hs
  obtain ⟨b, _, rfl⟩ := mem_Sfac.mp hs
  exact mem_S.mpr ⟨b, rfl⟩

lemma Sfac_disj {j l : Fin r} (h : j ≠ l) : Disjoint (Sfac r d j) (Sfac r d l) := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  obtain ⟨b, hb, rfl⟩ := mem_Sfac.mp hs
  obtain ⟨b', hb', he⟩ := mem_Sfac.mp hs'
  have := branch_inj he
  subst this
  exact h (hb.symm.trans hb')

lemma card_S : (S r d).card = 2 * r * d := by
  rw [S, Finset.card_image_of_injective _ branch_inj, Finset.card_univ]
  simp [Fintype.card_prod]
  ring

lemma card_Sfac (j : Fin r) : (Sfac r d j).card = 2 * d := by
  rw [Sfac, Finset.card_image_of_injOn branch_inj.injOn]
  have : (Finset.univ.filter fun b : Branch r d => b.1 = j) = {j} ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ]
  simp [Fintype.card_prod]
  ring

end L44

open L44 in
/-- **Lemma 4.4** (relative-operation fibres), arXiv:2609.18747v1, pp. 13–14. -/
theorem solution (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let K : ℝ := 2 * r * d
    let k : ℝ := 2 * d
    let same : Finset (G r d × G r d) :=
      Finset.univ.biUnion fun j => (Sfac r d j ×ˢ Sfac r d j).filter fun p => p.1 ≠ p.2
    let mixed : Finset (G r d × G r d) :=
      (Finset.univ.filter fun jl : Fin r × Fin r => jl.1 ≠ jl.2).biUnion
        fun jl => Sfac r d jl.1 ×ˢ Sfac r d jl.2
    -- identity fibre
    fibre (S r d) 1 = (S r d).image (fun s => (s, s)) ∧
    ((fibre (S r d) 1).card : ℝ) = K ∧
    -- same-factor fibres
    (∀ j, ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d j, s ≠ t → fibre (S r d) (mu (s, t)) = {(s, t)}) ∧
    ((same.image mu).card : ℝ) = r * k * (k - 1) ∧ r * k * (k - 1) = K ^ 2 / r - K ∧
    -- mixed fibres
    (∀ j l, j ≠ l → ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d l,
      fibre (S r d) (mu (s, t)) = {(s, t), (t⁻¹, s⁻¹)} ∧ (s, t) ≠ (t⁻¹, s⁻¹)) ∧
    ((mixed.image mu).card : ℝ) = r * (r - 1) * k ^ 2 / 2 ∧
    r * (r - 1) * k ^ 2 / 2 = (r - 1) / (2 * r) * K ^ 2 ∧
    -- the three classes are disjoint and exhaust all fibres
    Tset (S r d) = {1} ∪ same.image mu ∪ mixed.image mu ∧
    Disjoint ({1} : Finset (G r d)) (same.image mu) ∧
    Disjoint ({1} : Finset (G r d)) (mixed.image mu) ∧
    Disjoint (same.image mu) (mixed.image mu) ∧
    -- (42)
    ((Tset (S r d)).card : ℝ) = 1 + (K ^ 2 / r - K) + (r - 1) / (2 * r) * K ^ 2 ∧
    ((Tset (S r d)).card : ℝ) = Mrk r K := by
  intro K k same mixed
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- membership in `same` and `mixed`
  have mem_same : ∀ p : G r d × G r d, p ∈ same ↔
      ∃ b c : Branch r d, b.1 = c.1 ∧ b ≠ c ∧ p = (branch b, branch c) := by
    intro p
    constructor
    · intro hp
      simp only [same, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_product] at hp
      obtain ⟨j, ⟨h1, h2⟩, h3⟩ := hp
      obtain ⟨b, hb, hbe⟩ := mem_Sfac.mp h1
      obtain ⟨c, hc, hce⟩ := mem_Sfac.mp h2
      refine ⟨b, c, hb.trans hc.symm, fun h => h3 ?_, ?_⟩
      · rw [← hbe, ← hce, h]
      · rw [hbe, hce]
    · rintro ⟨b, c, h1, h2, rfl⟩
      simp only [same, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨b.1, ⟨mem_Sfac.mpr ⟨b, rfl, rfl⟩, mem_Sfac.mpr ⟨c, h1.symm, rfl⟩⟩,
        fun h => h2 (branch_inj h)⟩
  have mem_mixed : ∀ p : G r d × G r d, p ∈ mixed ↔
      ∃ b c : Branch r d, b.1 ≠ c.1 ∧ p = (branch b, branch c) := by
    intro p
    constructor
    · intro hp
      simp only [mixed, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hp
      obtain ⟨⟨j, l⟩, hjl, h1, h2⟩ := hp
      obtain ⟨b, hb, hbe⟩ := mem_Sfac.mp h1
      obtain ⟨c, hc, hce⟩ := mem_Sfac.mp h2
      refine ⟨b, c, ?_, ?_⟩
      · rw [hb, hc]; exact hjl
      · rw [hbe, hce]
    · rintro ⟨b, c, h1, rfl⟩
      simp only [mixed, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      exact ⟨(b.1, c.1), h1, mem_Sfac.mpr ⟨b, rfl, rfl⟩, mem_Sfac.mpr ⟨c, rfl, rfl⟩⟩
  -- 1. the identity fibre
  have h1 : fibre (S r d) 1 = (S r d).image (fun s => (s, s)) := by
    ext ⟨s, t⟩
    simp only [fibre, Finset.mem_filter, Finset.mem_product, Finset.mem_image, mu, inv_mul_eq_one,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs, _⟩, rfl⟩
      exact ⟨s, hs, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, rfl⟩
  have h2 : ((fibre (S r d) 1).card : ℝ) = K := by
    rw [h1, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_S]
    simp only [K]
    push_cast
    ring
  -- 3. same-factor fibres
  have h3 : ∀ j, ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d j, s ≠ t →
      fibre (S r d) (mu (s, t)) = {(s, t)} := by
    intro j s hs t ht hst
    obtain ⟨b, hb, rfl⟩ := mem_Sfac.mp hs
    obtain ⟨c, hc, rfl⟩ := mem_Sfac.mp ht
    have hbc : b ≠ c := fun h => hst (by rw [h])
    ext ⟨s', t'⟩
    simp only [fibre, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs', ht'⟩, he⟩
      obtain ⟨b', rfl⟩ := mem_S.mp hs'
      obtain ⟨c', rfl⟩ := mem_S.mp ht'
      obtain ⟨e1, e2⟩ := same_fib (hb.trans hc.symm) hbc he
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨mem_S.mpr ⟨b, rfl⟩, mem_S.mpr ⟨c, rfl⟩⟩, rfl⟩
  -- 4. the number of same-factor fibres
  have hsame_inj : Set.InjOn mu (same : Set (G r d × G r d)) := by
    intro p hp p' hp' he
    obtain ⟨b, c, hbc1, hbc, rfl⟩ := (mem_same p).mp hp
    obtain ⟨b', c', _, _, rfl⟩ := (mem_same p').mp hp'
    obtain ⟨e1, e2⟩ := same_fib hbc1 hbc he.symm
    rw [e1, e2]
  have hcard_same : same.card = r * (2 * d * (2 * d) - 2 * d) := by
    simp only [same]
    rw [Finset.card_biUnion]
    · have : ∀ j : Fin r, ((Sfac r d j ×ˢ Sfac r d j).filter fun p => p.1 ≠ p.2) =
          (Sfac r d j).offDiag := by
        intro j
        ext p
        simp [Finset.mem_offDiag, and_assoc]
      simp_rw [this, Finset.offDiag_card, card_Sfac]
      simp
    · intro j _ l _ hjl
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
      exact Finset.disjoint_left.mp (Sfac_disj hjl) hp.1.1 hp'.1.1
  have h4 : ((same.image mu).card : ℝ) = r * k * (k - 1) := by
    rw [Finset.card_image_of_injOn hsame_inj, hcard_same]
    have : 2 * d ≤ 2 * d * (2 * d) := Nat.le_mul_of_pos_right _ (by omega)
    push_cast [Nat.cast_sub this]
    simp only [k]
    ring
  have h5 : (r : ℝ) * k * (k - 1) = K ^ 2 / r - K := by
    simp only [k, K]
    field_simp
  -- 6. mixed fibres
  have hcomm : ∀ b c : Branch r d, b.1 ≠ c.1 →
      mu ((branch c)⁻¹, (branch b)⁻¹) = mu (branch b, branch c) := by
    intro b c hbc
    simp only [mu, inv_inv]
    funext x
    simp only [Pi.mul_apply, Pi.inv_apply, branch_apply]
    by_cases hx : x = b.1
    · have : ¬ x = c.1 := fun h => hbc (hx.symm.trans h)
      rw [if_pos hx, if_neg this, one_mul, mul_one]
    · rw [if_neg hx, inv_one, one_mul, mul_one]
  have h6 : ∀ j l, j ≠ l → ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d l,
      fibre (S r d) (mu (s, t)) = {(s, t), (t⁻¹, s⁻¹)} ∧ (s, t) ≠ (t⁻¹, s⁻¹) := by
    intro j l hjl s hs t ht
    obtain ⟨b, hb, rfl⟩ := mem_Sfac.mp hs
    obtain ⟨c, hc, rfl⟩ := mem_Sfac.mp ht
    have hbc : b.1 ≠ c.1 := by rw [hb, hc]; exact hjl
    refine ⟨?_, ?_⟩
    · ext ⟨s', t'⟩
      simp only [fibre, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hs', ht'⟩, he⟩
        obtain ⟨b', rfl⟩ := mem_S.mp hs'
        obtain ⟨c', rfl⟩ := mem_S.mp ht'
        rcases mixed_fib hbc he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
        · right
          rw [e1, e2, branch_inv, branch_inv]
          exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨mem_S.mpr ⟨b, rfl⟩, mem_S.mpr ⟨c, rfl⟩⟩, rfl⟩
        · refine ⟨⟨?_, ?_⟩, hcomm b c hbc⟩
          · rw [branch_inv]; exact mem_S.mpr ⟨_, rfl⟩
          · rw [branch_inv]; exact mem_S.mpr ⟨_, rfl⟩
    · intro h
      have h' := (Prod.mk.inj h).1
      rw [branch_inv] at h'
      have := branch_inj h'
      exact hbc (congrArg Prod.fst this : b.1 = (flipB c).1)
  -- 7. the number of mixed fibres
  have hcard_mixed : mixed.card = (r * r - r) * (2 * d * (2 * d)) := by
    simp only [mixed]
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_product, card_Sfac]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      have : (Finset.univ.filter fun jl : Fin r × Fin r => jl.1 ≠ jl.2) =
          (Finset.univ : Finset (Fin r)).offDiag := by
        ext p
        simp [Finset.mem_offDiag]
      rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    · intro jl _ jl' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_product] at hp hp'
      by_cases h1 : jl.1 = jl'.1
      · have h2 : jl.2 ≠ jl'.2 := fun h2 => hne (Prod.ext h1 h2)
        exact Finset.disjoint_left.mp (Sfac_disj h2) hp.2 hp'.2
      · exact Finset.disjoint_left.mp (Sfac_disj h1) hp.1 hp'.1
  have hfib2 : ∀ g ∈ mixed.image mu, (mixed.filter fun p => mu p = g).card = 2 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨b, c, hbc, rfl⟩ := (mem_mixed p).mp hp
    have : (mixed.filter fun p' => mu p' = mu (branch b, branch c)) =
        {(branch b, branch c), (branch (flipB c), branch (flipB b))} := by
      ext ⟨s', t'⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hp', he⟩
        obtain ⟨b', c', _, he'⟩ := (mem_mixed _).mp hp'
        simp only [Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rcases mixed_fib hbc he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
        · right
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hp, rfl⟩
        · refine ⟨(mem_mixed _).mpr ⟨flipB c, flipB b, fun h => hbc h.symm, rfl⟩, ?_⟩
          rw [← branch_inv, ← branch_inv]
          exact hcomm b c hbc
    rw [this, Finset.card_pair]
    intro h
    have := branch_inj (congrArg Prod.fst h)
    exact hbc (congrArg Prod.fst this : b.1 = (flipB c).1)
  have h7 : ((mixed.image mu).card : ℝ) = r * (r - 1) * k ^ 2 / 2 := by
    have e := Finset.card_eq_sum_card_image mu mixed
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, hcard_mixed] at e
    have hle : r ≤ r * r := Nat.le_mul_self r
    have e' : ((r : ℝ) * r - r) * (2 * d * (2 * d)) = ((mixed.image mu).card : ℝ) * 2 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) e
      push_cast [Nat.cast_sub hle] at this
      exact this
    have e'' : ((mixed.image mu).card : ℝ) = ((r : ℝ) * r - r) * (2 * d * (2 * d)) / 2 := by
      rw [e']
      ring
    rw [e'']
    simp only [k]
    ring
  have h8 : (r : ℝ) * (r - 1) * k ^ 2 / 2 = (r - 1) / (2 * r) * K ^ 2 := by
    simp only [k, K]
    field_simp
  -- 9. the three classes exhaust `T = S⁻¹S`
  have h9 : Tset (S r d) = {1} ∪ same.image mu ∪ mixed.image mu := by
    ext g
    simp only [Tset, Finset.mem_image, Finset.mem_union, Finset.mem_singleton, Finset.mem_product]
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      obtain ⟨b, rfl⟩ := mem_S.mp hs
      obtain ⟨c, rfl⟩ := mem_S.mp ht
      by_cases hbc : b = c
      · left; left
        rw [hbc]
        exact (mu_eq_one c c).mpr rfl
      · by_cases h1 : b.1 = c.1
        · left; right
          exact ⟨_, (mem_same _).mpr ⟨b, c, h1, hbc, rfl⟩, rfl⟩
        · right
          exact ⟨_, (mem_mixed _).mpr ⟨b, c, h1, rfl⟩, rfl⟩
    · rintro ((rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · let b0 : Branch r d := (⟨0, by omega⟩, ⟨0, by omega⟩, true)
        exact ⟨(branch b0, branch b0), ⟨mem_S.mpr ⟨b0, rfl⟩, mem_S.mpr ⟨b0, rfl⟩⟩,
          (mu_eq_one b0 b0).mpr rfl⟩
      · obtain ⟨b, c, _, _, rfl⟩ := (mem_same p).mp hp
        exact ⟨_, ⟨mem_S.mpr ⟨b, rfl⟩, mem_S.mpr ⟨c, rfl⟩⟩, rfl⟩
      · obtain ⟨b, c, _, rfl⟩ := (mem_mixed p).mp hp
        exact ⟨_, ⟨mem_S.mpr ⟨b, rfl⟩, mem_S.mpr ⟨c, rfl⟩⟩, rfl⟩
  -- 10–12. disjointness
  have h10 : Disjoint ({1} : Finset (G r d)) (same.image mu) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, he⟩
    obtain ⟨b, c, _, hbc, rfl⟩ := (mem_same p).mp hp
    exact hbc ((mu_eq_one b c).mp he)
  have h11 : Disjoint ({1} : Finset (G r d)) (mixed.image mu) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, he⟩
    obtain ⟨b, c, hbc, rfl⟩ := (mem_mixed p).mp hp
    exact hbc (congrArg Prod.fst ((mu_eq_one b c).mp he))
  have h12 : Disjoint (same.image mu) (mixed.image mu) := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p', hp', he⟩ := Finset.mem_image.mp hg'
    obtain ⟨b, c, hbc1, hbc, rfl⟩ := (mem_same p).mp hp
    obtain ⟨b', c', hbc1', rfl⟩ := (mem_mixed p').mp hp'
    obtain ⟨e1, e2⟩ := same_fib hbc1 hbc he
    rw [e1, e2] at hbc1'
    exact hbc1' hbc1
  -- 13–14. `|S⁻¹S| = M_{r,K}`
  have hcardT : (Tset (S r d)).card = 1 + (same.image mu).card + (mixed.image mu).card := by
    rw [h9, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h11, h12⟩),
      Finset.card_union_of_disjoint h10, Finset.card_singleton]
  have h13 : ((Tset (S r d)).card : ℝ) = 1 + (K ^ 2 / r - K) + (r - 1) / (2 * r) * K ^ 2 := by
    rw [hcardT]
    push_cast
    rw [h4, h5, h7, h8]
  have h14 : ((Tset (S r d)).card : ℝ) = Mrk r K := by
    rw [h13]
    simp only [Mrk]
    field_simp
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
