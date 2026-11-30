-- Prove2me | solution 1 for CalkinWilf.hyperbinaryCount_coprime_succ
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T22:31:03.432084+00:00
-- url     : https://prove2.me/submissions/2b06d7a5-ca55-4ff2-9f82-f4a250361721

import Mathlib
import Definitions.hex_50.hex_03.Def_CalkinWilf_hyperbinaryCount

/-! Proof outline (Calkin–Wilf 2000, p.362).
A representation `c` of `n` splits as its lowest digit `c 0` and the shifted `sh c`, with
`n = c 0 + 2 * ws (sh c)`. For `n = 2m+1` the digit is 1, so reps of `2m+1` match reps of `m`;
for `n = 2m+2` the digit is 2 (reps of `m`) or 0 (reps of `m+1`). Finiteness follows by strong
induction along the same equivalences; `b 0 = 1` because a zero weighted sum forces `c = 0`. -/

/-! Coprimality: strong induction, `gcd(b j, b j + b(j+1)) = gcd(b j, b(j+1))` and symmetrically. -/


namespace CalkinWilfAux

open CalkinWilf Finsupp

/-- Weighted sum `∑ c i * 2 ^ i`. -/
def ws (c : ℕ →₀ ℕ) : ℕ := c.sum fun i k => k * 2 ^ i

/-- Shift down: `sh c i = c (i + 1)`. -/
noncomputable def sh (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c.comapDomain Nat.succ Nat.succ_injective.injOn

/-- Put `a` at `0` and `d` shifted up by one. -/
noncomputable def un (a : ℕ) (d : ℕ →₀ ℕ) : ℕ →₀ ℕ := single 0 a + mapDomain Nat.succ d

lemma sh_apply (c : ℕ →₀ ℕ) (i : ℕ) : sh c i = c (i + 1) := by
  simp [sh, comapDomain_apply]

lemma un_zero (a : ℕ) (d : ℕ →₀ ℕ) : un a d 0 = a := by
  simp [un, mapDomain_of_notMem_range]

lemma un_succ (a : ℕ) (d : ℕ →₀ ℕ) (j : ℕ) : un a d (j + 1) = d j := by
  simp only [un, coe_add, Pi.add_apply]
  rw [single_eq_of_ne (by omega), zero_add]
  exact mapDomain_apply Nat.succ_injective d j

lemma sh_un (a : ℕ) (d : ℕ →₀ ℕ) : sh (un a d) = d := by
  ext j; rw [sh_apply, un_succ]

lemma un_sh (c : ℕ →₀ ℕ) : un (c 0) (sh c) = c := by
  ext i; rcases i with _ | j
  · exact un_zero _ _
  · rw [un_succ, sh_apply]

lemma ws_un (a : ℕ) (d : ℕ →₀ ℕ) : ws (un a d) = a + 2 * ws d := by
  unfold ws un
  rw [sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), sum_single_index (by simp),
    sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  apply Finsupp.sum_congr
  intro i _; ring

lemma ws_eq (c : ℕ →₀ ℕ) : ws c = c 0 + 2 * ws (sh c) := by
  conv_lhs => rw [← un_sh c]
  exact ws_un _ _

lemma rep_iff (n : ℕ) (c : ℕ →₀ ℕ) :
    IsHyperbinaryRep n c ↔ (c 0 ≤ 2 ∧ ∀ i, sh c i ≤ 2) ∧ c 0 + 2 * ws (sh c) = n := by
  unfold IsHyperbinaryRep
  rw [show (c.sum fun i k => k * 2 ^ i) = ws c from rfl, ws_eq]
  simp only [sh_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 0, fun i => h1 _⟩, h2⟩
  · rintro ⟨⟨h1, h1'⟩, h2⟩
    refine ⟨fun i => ?_, h2⟩
    rcases i with _ | i
    · exact h1
    · exact h1' i

/-- Representations of `n = a + 2m` with lowest digit `a` match representations of `m`. -/
noncomputable def eqv (n a m : ℕ) (ha : a ≤ 2) (hn : n = a + 2 * m) :
    {c // IsHyperbinaryRep n c ∧ c 0 = a} ≃ {d // IsHyperbinaryRep m d} where
  toFun x := ⟨sh x.1, by
    obtain ⟨c, hc, h0⟩ := x
    rw [rep_iff] at hc
    refine ⟨hc.1.2, ?_⟩
    show ws (sh c) = m
    omega⟩
  invFun y := ⟨un a y.1, by
    obtain ⟨d, hd⟩ := y
    refine ⟨?_, un_zero _ _⟩
    rw [rep_iff, sh_un, un_zero]
    exact ⟨⟨ha, hd.1⟩, by rw [hn, show ws d = m from hd.2]⟩⟩
  left_inv x := by
    obtain ⟨c, hc, h0⟩ := x
    subst h0
    exact Subtype.ext (un_sh c)
  right_inv y := Subtype.ext (sh_un _ _)

noncomputable def eOdd (m : ℕ) :
    {c // IsHyperbinaryRep (2 * m + 1) c} ≃ {d // IsHyperbinaryRep m d} :=
  (Equiv.subtypeEquivRight fun c => by
    constructor
    · intro h
      refine ⟨h, ?_⟩
      have := (rep_iff _ c).1 h
      omega
    · exact fun h => h.1).trans (eqv (2 * m + 1) 1 m (by norm_num) (by ring))

noncomputable def eEven (m : ℕ) :
    {c // IsHyperbinaryRep (2 * m + 2) c} ≃
      {d // IsHyperbinaryRep m d} ⊕ {d // IsHyperbinaryRep (m + 1) d} := by
  classical
  refine (Equiv.subtypeEquivRight (q := fun c =>
      (IsHyperbinaryRep (2 * m + 2) c ∧ c 0 = 2) ∨ (IsHyperbinaryRep (2 * m + 2) c ∧ c 0 = 0))
      fun c => ?_).trans ((subtypeOrEquiv _ _ ?_).trans
      (Equiv.sumCongr (eqv _ 2 m (by norm_num) (by ring)) (eqv _ 0 (m + 1) (by norm_num) (by ring))))
  · constructor
    · intro h
      have := (rep_iff _ c).1 h
      by_cases h2 : c 0 = 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (h | h) <;> exact h.1
  · intro r hp hq c hrc
    have h1 := (hp c hrc).2
    have h2 := (hq c hrc).2
    rw [h1] at h2
    exact absurd h2 (by norm_num)

lemma card_zero : hyperbinaryCount 0 = 1 := by
  unfold hyperbinaryCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨0, by simp [IsHyperbinaryRep]⟩⟩⟩
  have key : ∀ x : {c // IsHyperbinaryRep 0 c}, x.1 = 0 := by
    rintro ⟨c, -, hc⟩
    ext i
    by_contra h
    have hi : i ∈ c.support := mem_support_iff.2 h
    rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hc
    have := hc i hi
    simp only [mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
      or_false] at this
    exact h this
  rw [key x, key y]

lemma finite_rep (n : ℕ) : Finite {c // IsHyperbinaryRep n c} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | j
    · apply Nat.finite_of_card_ne_zero
      have := card_zero
      unfold hyperbinaryCount at this
      rw [this]; norm_num
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      have := ih j (by omega)
      have := ih (j + 1) (by omega)
      exact Finite.of_equiv _ (eEven j).symm
  · have := ih j (by omega)
    exact Finite.of_equiv _ (eOdd j).symm

lemma recurrence : hyperbinaryCount 0 = 1 ∧
      ∀ n : ℕ, hyperbinaryCount (2 * n + 1) = hyperbinaryCount n ∧
        hyperbinaryCount (2 * n + 2) = hyperbinaryCount n + hyperbinaryCount (n + 1) := by
  refine ⟨card_zero, fun n => ⟨Nat.card_congr (eOdd n), ?_⟩⟩
  have := finite_rep n
  have := finite_rep (n + 1)
  unfold hyperbinaryCount
  rw [Nat.card_congr (eEven n), Nat.card_sum]


section abstract

variable (b : ℕ → ℕ) (h0 : b 0 = 1)
  (h : ∀ n : ℕ, b (2 * n + 1) = b n ∧ b (2 * n + 2) = b n + b (n + 1))
include h0 h

lemma shape (n : ℕ) : (n = 0 ∧ b n = 1 ∧ b (n + 1) = 1) ∨
    (∃ j, n = 2 * j + 1 ∧ b n = b j ∧ b (n + 1) = b j + b (j + 1)) ∨
    (∃ j, n = 2 * j + 2 ∧ b n = b j + b (j + 1) ∧ b (n + 1) = b (j + 1)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | j
    · left; have := (h 0).1; simp only [mul_zero, zero_add] at this; simp [h0, this]
    · right; right
      refine ⟨j, by ring, ?_, ?_⟩
      · rw [show 2 * (j + 1) = 2 * j + 2 by ring, (h j).2]
      · rw [show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 by ring, (h (j + 1)).1]
  · right; left
    exact ⟨j, rfl, (h j).1, by rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, (h j).2]⟩

lemma coprime (n : ℕ) : Nat.Coprime (b n) (b (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases shape b h0 h n with ⟨-, h1, -⟩ | ⟨j, rfl, h1, h2⟩ | ⟨j, rfl, h1, h2⟩
  · rw [h1]; exact Nat.coprime_one_left _
  · rw [h1, h2, Nat.coprime_self_add_right]; exact ih j (by omega)
  · rw [h1, h2, Nat.coprime_add_self_left]; exact ih j (by omega)

end abstract

end CalkinWilfAux

open CalkinWilf in
theorem solution (n : ℕ) :
    Nat.Coprime (hyperbinaryCount n) (hyperbinaryCount (n + 1)) :=
  CalkinWilfAux.coprime _ CalkinWilfAux.recurrence.1 CalkinWilfAux.recurrence.2 n
