-- Prove2me | solution 1 for MultiIssueMediation.exists_precedence_order
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-01T11:10:30.686592+00:00
-- url     : https://prove2.me/submissions/0f2ed0a6-fa88-47e9-99e4-2f79f4228bff

import Mathlib
import Definitions.hex_6b.hex_53.Def_MultiIssueMediation_RuleGeometry

open MultiIssueMediation

namespace MIMPrecOrder

/-! ### An explicit consistent ordering for every type -/

/-- Category of an issue-`X` alternative for type `t` of negotiator `i`: acceptable `2`, the
outside option `1`, unacceptable `0`. -/
def xcat {m : ℕ} (i : Negotiator) (t : Fin m) : Option (Fin m) → ℕ
  | none => 1
  | some a => match i with
    | .one => if a.val ≤ t.val then 2 else 0
    | .two => if t.val ≤ a.val then 2 else 0

/-- Public score of an alternative for negotiator `i` (larger is better); outside option `0`. -/
def pscore {m : ℕ} (i : Negotiator) : Option (Fin m) → ℕ
  | none => 0
  | some a => match i with
    | .one => m - a.val
    | .two => a.val + 1

/-- Lexicographic comparison `(c, u, v) ≥ (c', u', v')`. -/
def lexGE (c u v c' u' v' : ℕ) : Prop :=
  c' < c ∨ (c' = c ∧ (u' < u ∨ (u' = u ∧ v' ≤ v)))

/-- The standard ordering of type `t` of negotiator `i`: compare the category of `x`, then the
public score of `y`, then the public score of `x`. -/
def stdOrd {m : ℕ} (i : Negotiator) (t : Fin m) (b b' : Bundle m) : Prop :=
  lexGE (xcat i t b.1) (pscore i b.2) (pscore i b.1) (xcat i t b'.1) (pscore i b'.2)
    (pscore i b'.1)

lemma xcat_le_two {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    xcat i t x ≤ 2 := by
  rcases x with _ | a
  · show 1 ≤ 2
    omega
  · cases i <;> simp only [xcat] <;> split_ifs <;> omega

lemma xcat_some_ne_one {m : ℕ} (i : Negotiator) (t : Fin m) (a : Fin m) :
    xcat i t (some a) ≠ 1 := by
  cases i <;> simp only [xcat] <;> split_ifs <;> omega

/-- The two possible categories of an alternative for negotiator 1, in `omega`-ready form. -/
lemma xcat_one {m : ℕ} (t a : Fin m) :
    (a.val ≤ t.val ∧ xcat .one t (some a) = 2) ∨ (t.val < a.val ∧ xcat .one t (some a) = 0) := by
  by_cases h : a.val ≤ t.val
  · refine Or.inl ⟨h, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 0
    rw [if_neg h]

/-- The two possible categories of an alternative for negotiator 2, in `omega`-ready form. -/
lemma xcat_two {m : ℕ} (t a : Fin m) :
    (t.val ≤ a.val ∧ xcat .two t (some a) = 2) ∨ (a.val < t.val ∧ xcat .two t (some a) = 0) := by
  by_cases h : t.val ≤ a.val
  · refine Or.inl ⟨h, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 0
    rw [if_neg h]

lemma acc_iff {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    x ∈ acceptable i t ↔ xcat i t x = 2 := by
  rcases x with _ | a
  · exact ⟨fun h => (h : False).elim, fun h => by simp [xcat] at h⟩
  · cases i
    · change a ≤ t ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]
    · change t ≤ a ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]

/-- A strict improvement on issue `X` raises the category, or keeps it and raises the score. -/
lemma x_mono {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (h : issueXPrefers i t x x') :
    xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧ pscore i x' < pscore i x) := by
  rcases x with _ | a <;> rcases x' with _ | b
  · exact (h : False).elim
  · have hb := b.isLt
    cases i
    · have h' : ¬ b.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : ¬ t.val ≤ b.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    cases i
    · have h' : a.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : t.val ≤ a.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega
    · have h' : b.val < a.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega

/-- A strict improvement on issue `Y` raises the score. -/
lemma y_mono {m : ℕ} (i : Negotiator) (y y' : Option (Fin m)) (h : issueYPrefers i y y') :
    pscore i y' < pscore i y := by
  rcases y with _ | a <;> rcases y' with _ | b
  · exact (h : False).elim
  · exact (h : False).elim
  · have ha := a.isLt
    cases i <;> simp only [pscore] <;> omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [pscore]
      omega
    · have h' : b.val < a.val := h
      simp only [pscore]
      omega

/-- The deal-breaker comparison is decided by the category alone. -/
lemma xcat_lt_of_db {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (hx : x ∈ acceptable i t ∨ x = none) (hx' : x' ∉ acceptable i t) (hne : x ≠ x') :
    xcat i t x' < xcat i t x := by
  have h2 : xcat i t x' ≠ 2 := fun h => hx' ((acc_iff i t x').2 h)
  have hle := xcat_le_two i t x'
  rcases hx with hx | rfl
  · have := (acc_iff i t x).1 hx
    omega
  · rcases x' with _ | b
    · exact absurd rfl hne
    · have h1 := xcat_some_ne_one i t b
      show xcat i t (some b) < 1
      omega

/-- The standard ordering is a consistent ordering (Definition 1). -/
lemma stdOrd_consistent {m : ℕ} (i : Negotiator) (t : Fin m) :
    IsConsistentOrdering i t (stdOrd i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b b'
    simp only [stdOrd, lexGE]
    omega
  · intro b b' b'' h1 h2
    simp only [stdOrd, lexGE] at h1 h2 ⊢
    omega
  · intro x x' y y' hne hx hy
    have hX := hx.imp (x_mono i t x x') id
    have hY := hy.imp (y_mono i y y') id
    simp only [StrictlyPrefers, stdOrd, lexGE]
    rcases hX with hX | rfl <;> rcases hY with hY | rfl
    · omega
    · omega
    · omega
    · exact absurd rfl hne
  · intro x x' y y' _ _ hx hx' hne
    simp only [stdOrd, lexGE]
    exact Or.inl (xcat_lt_of_db i t x x' hx hx' hne)
  · intro x x' hx hx' hpref
    rcases x with _ | a
    · exact absurd hx (fun h => h)
    rcases x' with _ | b
    · exact absurd hx' (fun h => h)
    have hca := (acc_iff i t (some a)).1 hx
    have hcb := (acc_iff i t (some b)).1 hx'
    have ha := a.isLt
    have hb := b.isLt
    have hlog : ∀ c : Fin m, logroll (some c) = some c.rev := fun _ => rfl
    -- `xcat` and `pscore` stay opaque for `omega`; their values are supplied as equations.
    simp only [stdOrd, lexGE, hlog]
    cases i
    · have h' : a.val < b.val := hpref
      have e1 : pscore Negotiator.one (some a.rev) = m - (m - (a.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.one (some b.rev) = m - (m - (b.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      omega
    · have h' : b.val < a.val := hpref
      have e1 : pscore Negotiator.two (some a.rev) = m - (a.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.two (some b.rev) = m - (b.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      omega


/-- `stdOrd` between two explicit pairs, unfolded without any simplification. -/
lemma stdOrd_mk {m : ℕ} (i : Negotiator) (t : Fin m) (x y x' y' : Option (Fin m)) :
    stdOrd i t (x, y) (x', y') ↔ (xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧
      (pscore i y' < pscore i y ∨ (pscore i y' = pscore i y ∧ pscore i x' ≤ pscore i x)))) :=
  Iff.rfl

lemma xcat_one_of_le {m : ℕ} {t a : Fin m} (h : a.val ≤ t.val) :
    xcat Negotiator.one t (some a) = 2 := by
  show (if a.val ≤ t.val then 2 else 0) = 2
  rw [if_pos h]

lemma xcat_two_of_le {m : ℕ} {t a : Fin m} (h : t.val ≤ a.val) :
    xcat Negotiator.two t (some a) = 2 := by
  show (if t.val ≤ a.val then 2 else 0) = 2
  rw [if_pos h]

/-! ### Individual rationality and efficiency -/

/-- A bundle that differs from `f_{ℓ,j}` and weakly improves both issues for both negotiators is
strictly preferred by every consistent ordering (monotonicity), contradicting efficiency. -/
lemma improve_contra {m : ℕ} {f : MediationRule m} (hE : Efficient f) {ℓ j : Fin m}
    {x0 y0 : Option (Fin m)} (hf : f ℓ j = (x0, y0)) (x y : Option (Fin m))
    (hne : (x, y) ≠ (x0, y0))
    (hx1 : issueXPrefers Negotiator.one ℓ x x0 ∨ x = x0)
    (hy1 : issueYPrefers Negotiator.one y y0 ∨ y = y0)
    (hx2 : issueXPrefers Negotiator.two j x x0 ∨ x = x0)
    (hy2 : issueYPrefers Negotiator.two y y0 ∨ y = y0) : False := by
  apply hE
  refine ⟨ℓ, j, (x, y), ?_, Negotiator.one, stdOrd Negotiator.one ℓ,
    stdOrd_consistent Negotiator.one ℓ, ?_⟩
  · intro i R hR
    have hR' : IsConsistentOrdering i (typeAt i ℓ j) R := hR
    rw [hf]
    cases i
    · exact (hR'.monotonicity x x0 y y0 hne hx1 hy1).1
    · exact (hR'.monotonicity x x0 y y0 hne hx2 hy2).1
  · rw [hf]
    exact (stdOrd_consistent Negotiator.one ℓ).monotonicity x x0 y y0 hne hx1 hy1


/-- On the diagonal: `f_{k,k} = (x_k, y)` with `y ≠ o_Y` (IR with the standard orderings forces
`x ∈ {o_X, x_k}`; efficiency excludes `o_X` and `o_Y`). -/
lemma diag_shape {m : ℕ} {f : MediationRule m} (hE : Efficient f)
    (hIR : IndividuallyRational f) (k : Fin m) : ∃ c : Fin m, f k k = (some k, some c) := by
  have h1 : stdOrd Negotiator.one k (f k k) (none, none) :=
    hIR Negotiator.one k k (stdOrd Negotiator.one k) (stdOrd_consistent Negotiator.one k)
  have h2 : stdOrd Negotiator.two k (f k k) (none, none) :=
    hIR Negotiator.two k k (stdOrd Negotiator.two k) (stdOrd_consistent Negotiator.two k)
  obtain ⟨x, y, hfk⟩ : ∃ x y : Option (Fin m), f k k = (x, y) := ⟨(f k k).1, (f k k).2, rfl⟩
  rw [hfk, stdOrd_mk] at h1 h2
  rcases x with _ | a
  · exfalso
    exact improve_contra hE hfk (some k) y (by simp) (Or.inl (show k ≤ k from le_refl k))
      (Or.inr rfl) (Or.inl (show k ≤ k from le_refl k)) (Or.inr rfl)
  · have ha : a = k := by
      have n1 : xcat Negotiator.one k (none : Option (Fin m)) = 1 := rfl
      have n2 : xcat Negotiator.two k (none : Option (Fin m)) = 1 := rfl
      have c1 := xcat_one k a
      have c2 := xcat_two k a
      exact Fin.ext (by omega)
    rw [ha] at hfk
    rcases y with _ | c
    · exfalso
      exact improve_contra hE hfk (some k) (some k) (by simp) (Or.inr rfl) (Or.inl trivial)
        (Or.inr rfl) (Or.inl trivial)
    · exact ⟨c, hfk⟩

/-! ### Strategy-proofness at one cell below the diagonal -/

/-- The four strategy-proofness comparisons at a cell `(ℓ, j)` with upper neighbour
`f_{p,j} = (x_α, y_u)` (`p = ℓ - 1`) and right neighbour `f_{ℓ,q} = (x_β, y_v)` (`q = j + 1`),
for the standard orderings, force `f_{ℓ,j}` to be one of the two neighbours. -/
lemma cell_core {m : ℕ} {ℓ j p q α β u v : Fin m} (hp : p.val + 1 = ℓ.val)
    (hq : q.val = j.val + 1) (hαj : j.val ≤ α.val) (hαp : α.val ≤ p.val)
    (hβq : q.val ≤ β.val) (hβl : β.val ≤ ℓ.val) {b : Bundle m}
    (h1 : stdOrd Negotiator.one ℓ b (some α, some u))
    (h2 : stdOrd Negotiator.one p (some α, some u) b)
    (h3 : stdOrd Negotiator.two j b (some β, some v))
    (h4 : stdOrd Negotiator.two q (some β, some v) b) :
    (b = (some α, some u) ∨ b = (some β, some v)) ∧
      (v.val < u.val ∨ (v.val = u.val ∧ β.val ≤ α.val)) := by
  have hu := u.isLt
  have hv := v.isLt
  have ha1 : xcat Negotiator.one ℓ (some α) = 2 := xcat_one_of_le (by omega)
  have ha2 : xcat Negotiator.one p (some α) = 2 := xcat_one_of_le hαp
  have hb3 : xcat Negotiator.two j (some β) = 2 := xcat_two_of_le (by omega)
  have hb4 : xcat Negotiator.two q (some β) = 2 := xcat_two_of_le hβq
  have pu : pscore Negotiator.one (some u) = m - u.val := rfl
  have pα : pscore Negotiator.one (some α) = m - α.val := rfl
  have pv : pscore Negotiator.two (some v) = v.val + 1 := rfl
  have pβ : pscore Negotiator.two (some β) = β.val + 1 := rfl
  obtain ⟨x, y⟩ := b
  rw [stdOrd_mk] at h1 h2 h3 h4
  rcases x with _ | a
  · exfalso
    have n1 : xcat Negotiator.one ℓ (none : Option (Fin m)) = 1 := rfl
    clear h2 h3 h4
    omega
  · have ha := a.isLt
    have pa1 : pscore Negotiator.one (some a) = m - a.val := rfl
    have pa2 : pscore Negotiator.two (some a) = a.val + 1 := rfl
    rcases y with _ | e
    · exfalso
      have n0 : pscore Negotiator.one (none : Option (Fin m)) = 0 := rfl
      have c1 := xcat_one ℓ a
      clear h2 h3 h4
      omega
    · have he := e.isLt
      have pe1 : pscore Negotiator.one (some e) = m - e.val := rfl
      have pe2 : pscore Negotiator.two (some e) = e.val + 1 := rfl
      have hA : a.val ≤ ℓ.val ∧ (e.val < u.val ∨ (e.val = u.val ∧ a.val ≤ α.val)) := by
        have c1 := xcat_one ℓ a
        clear h2 h3 h4
        omega
      have hB : j.val ≤ a.val ∧ (v.val < e.val ∨ (e.val = v.val ∧ β.val ≤ a.val)) := by
        have c3 := xcat_two j a
        clear h1 h2 h4
        omega
      have hC : p.val < a.val ∨ u.val < e.val ∨ (e.val = u.val ∧ α.val ≤ a.val) := by
        have c2 := xcat_one p a
        clear h1 h3 h4
        omega
      have hD : a.val < q.val ∨ e.val < v.val ∨ (e.val = v.val ∧ a.val ≤ β.val) := by
        have c4 := xcat_two q a
        clear h1 h2 h3
        omega
      clear h1 h2 h3 h4
      have key : ((a.val = α.val ∧ e.val = u.val) ∨ (a.val = β.val ∧ e.val = v.val)) ∧
          (v.val < u.val ∨ (v.val = u.val ∧ β.val ≤ α.val)) := by omega
      refine ⟨?_, key.2⟩
      rcases key.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · left
        rw [Fin.ext k1, Fin.ext k2]
      · right
        rw [Fin.ext k1, Fin.ext k2]

/-- Along the diagonal the `Y`-part strictly decreases: `f_{k,k} = (x_k, y_c)` and
`f_{k+1,k+1} = (x_{k+1}, y_{c₁})` give `c₁ < c` (cell `(k+1, k)`). -/
lemma diag_dec {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f) {k k1 : Fin m}
    (hk : k1.val = k.val + 1) {c c1 : Fin m} (hc : f k k = (some k, some c))
    (hc1 : f k1 k1 = (some k1, some c1)) : c1.val < c.val := by
  have h1 : stdOrd Negotiator.one k1 (f k1 k) (f k k) :=
    hSP.1 k1 k k (stdOrd Negotiator.one k1) (stdOrd_consistent Negotiator.one k1)
  have h2 : stdOrd Negotiator.one k (f k k) (f k1 k) :=
    hSP.1 k k1 k (stdOrd Negotiator.one k) (stdOrd_consistent Negotiator.one k)
  have h3 : stdOrd Negotiator.two k (f k1 k) (f k1 k1) :=
    hSP.2 k1 k k1 (stdOrd Negotiator.two k) (stdOrd_consistent Negotiator.two k)
  have h4 : stdOrd Negotiator.two k1 (f k1 k1) (f k1 k) :=
    hSP.2 k1 k1 k (stdOrd Negotiator.two k1) (stdOrd_consistent Negotiator.two k1)
  rw [hc] at h1 h2
  rw [hc1] at h3 h4
  have key := (cell_core (ℓ := k1) (j := k) (p := k) (q := k1) (α := k) (β := k1)
    (by omega) hk le_rfl le_rfl le_rfl le_rfl h1 h2 h3 h4).2
  omega

/-- A strictly decreasing sequence `g` on `Fin m`: `g k' + d ≤ g k` when `k' = k + d`. -/
lemma dec_chain {m : ℕ} (g : Fin m → ℕ)
    (hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → g k1 < g k) :
    ∀ d : ℕ, ∀ k k' : Fin m, k'.val = k.val + d → g k' + d ≤ g k := by
  intro d
  induction d with
  | zero =>
    intro k k' h
    have hkk : k' = k := Fin.ext (by omega)
    rw [hkk]
    omega
  | succ d ih =>
    intro k k' h
    have hk' := k'.isLt
    obtain ⟨k'', hk''⟩ : ∃ k'' : Fin m, k''.val = k.val + d := ⟨⟨k.val + d, by omega⟩, rfl⟩
    have h1 := ih k k'' hk''
    have h2 := hdec k'' k' (by omega)
    omega

/-- A strictly decreasing sequence `Fin m → [0, m)` is `k ↦ m - 1 - k`. -/
lemma dec_chain_eq {m : ℕ} (g : Fin m → ℕ) (hbound : ∀ k, g k < m)
    (hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → g k1 < g k) (k : Fin m) :
    g k = m - 1 - k.val := by
  have hk := k.isLt
  obtain ⟨z, hz⟩ : ∃ z : Fin m, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin m, t.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  have h1 := dec_chain g hdec k.val z k (by omega)
  have h2 := dec_chain g hdec (m - 1 - k.val) k t (by omega)
  have h3 := hbound z
  omega

/-- **Part ii.** `f_{k,k} = b_k` for every `k`. -/
lemma diag_eq {m : ℕ} {f : MediationRule m} (hE : Efficient f) (hIR : IndividuallyRational f)
    (hSP : StrategyProof f) (k : Fin m) : f k k = logrollBundle k := by
  choose D hD using diag_shape hE hIR
  have hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → (D k1).val < (D k).val :=
    fun k k1 h => diag_dec hSP h (hD k) (hD k1)
  have hval : (D k).val = m - 1 - k.val :=
    dec_chain_eq (fun k => (D k).val) (fun k => (D k).isLt) hdec k
  have hDk : D k = k.rev := Fin.ext (by rw [Fin.val_rev]; omega)
  show f k k = (some k, some k.rev)
  rw [hD k, hDk]


/-! ### On and below the diagonal: every value is a logrolling bundle of its interval -/

/-- Strategy-proofness at a cell `(ℓ, j)`, `ℓ > j`, whose neighbours are `f_{ℓ-1,j} = b_α` and
`f_{ℓ,j+1} = b_β`: the value is one of the two neighbours, and `α ≤ β`. -/
lemma cell_step {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f) {ℓ j p q α β : Fin m}
    (hp : p.val + 1 = ℓ.val) (hq : q.val = j.val + 1)
    (hαj : j.val ≤ α.val) (hαp : α.val ≤ p.val) (hβq : q.val ≤ β.val) (hβl : β.val ≤ ℓ.val)
    (hfa : f p j = logrollBundle α) (hfb : f ℓ q = logrollBundle β) :
    (f ℓ j = logrollBundle α ∨ f ℓ j = logrollBundle β) ∧ α.val ≤ β.val := by
  have h1 : stdOrd Negotiator.one ℓ (f ℓ j) (f p j) :=
    hSP.1 ℓ p j (stdOrd Negotiator.one ℓ) (stdOrd_consistent Negotiator.one ℓ)
  have h2 : stdOrd Negotiator.one p (f p j) (f ℓ j) :=
    hSP.1 p ℓ j (stdOrd Negotiator.one p) (stdOrd_consistent Negotiator.one p)
  have h3 : stdOrd Negotiator.two j (f ℓ j) (f ℓ q) :=
    hSP.2 ℓ j q (stdOrd Negotiator.two j) (stdOrd_consistent Negotiator.two j)
  have h4 : stdOrd Negotiator.two q (f ℓ q) (f ℓ j) :=
    hSP.2 ℓ q j (stdOrd Negotiator.two q) (stdOrd_consistent Negotiator.two q)
  rw [hfa] at h1 h2
  rw [hfb] at h3 h4
  obtain ⟨hor, hlt⟩ := cell_core (u := α.rev) (v := β.rev) hp hq hαj hαp hβq hβl h1 h2 h3 h4
  refine ⟨hor, ?_⟩
  have e1 : (α.rev).val = m - (α.val + 1) := Fin.val_rev α
  have e2 : (β.rev).val = m - (β.val + 1) := Fin.val_rev β
  have := α.isLt
  have := β.isLt
  omega

/-- On and below the diagonal, `f_{ℓ,j} = b_k` for some `j ≤ k ≤ ℓ` (induction on `ℓ - j`). -/
lemma below_vals {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f)
    (hdiag : ∀ k : Fin m, f k k = logrollBundle k) :
    ∀ d : ℕ, ∀ j ℓ : Fin m, ℓ.val = j.val + d →
      ∃ k : Fin m, j.val ≤ k.val ∧ k.val ≤ ℓ.val ∧ f ℓ j = logrollBundle k := by
  intro d
  induction d with
  | zero =>
    intro j ℓ h
    have hjl : ℓ = j := Fin.ext (by omega)
    rw [hjl]
    exact ⟨j, le_rfl, le_rfl, hdiag j⟩
  | succ d ih =>
    intro j ℓ h
    have hℓm := ℓ.isLt
    obtain ⟨p, hp⟩ : ∃ p : Fin m, p.val + 1 = ℓ.val :=
      ⟨⟨ℓ.val - 1, by omega⟩, show ℓ.val - 1 + 1 = ℓ.val by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin m, q.val = j.val + 1 := ⟨⟨j.val + 1, by omega⟩, rfl⟩
    obtain ⟨α, hα1, hα2, hfa⟩ := ih j p (by omega)
    obtain ⟨β, hβ1, hβ2, hfb⟩ := ih q ℓ (by omega)
    obtain ⟨hor, -⟩ := cell_step hSP hp hq hα1 hα2 hβ1 hβ2 hfa hfb
    rcases hor with h' | h'
    · exact ⟨α, hα1, by omega, h'⟩
    · exact ⟨β, by omega, hβ2, h'⟩

lemma lb_inj {m : ℕ} {a b : Fin m} (h : logrollBundle a = logrollBundle b) : a = b := by
  simp only [logrollBundle, Prod.mk.injEq, Option.some.injEq] at h
  exact h.1

/-- Type `t` of negotiator 1 ranks two acceptable logrolling bundles by index (larger is better
in the standard ordering). -/
lemma lb_one {m : ℕ} {t a a' : Fin m} (ha : a.val ≤ t.val) (ha' : a'.val ≤ t.val)
    (h : stdOrd Negotiator.one t (logrollBundle a) (logrollBundle a')) : a'.val ≤ a.val := by
  have h' := (stdOrd_mk Negotiator.one t (some a) (some a.rev) (some a') (some a'.rev)).1 h
  have c1 : xcat Negotiator.one t (some a) = 2 := xcat_one_of_le ha
  have c2 : xcat Negotiator.one t (some a') = 2 := xcat_one_of_le ha'
  have e1 : pscore Negotiator.one (some a.rev) = m - (m - (a.val + 1)) := by
    simp only [pscore, Fin.val_rev]
  have e2 : pscore Negotiator.one (some a'.rev) = m - (m - (a'.val + 1)) := by
    simp only [pscore, Fin.val_rev]
  have e3 : pscore Negotiator.one (some a) = m - a.val := rfl
  have e4 : pscore Negotiator.one (some a') = m - a'.val := rfl
  have := a.isLt
  have := a'.isLt
  omega

/-- Type `t` of negotiator 2 ranks two acceptable logrolling bundles by index (smaller is better
in the standard ordering). -/
lemma lb_two {m : ℕ} {t a a' : Fin m} (ha : t.val ≤ a.val) (ha' : t.val ≤ a'.val)
    (h : stdOrd Negotiator.two t (logrollBundle a) (logrollBundle a')) : a.val ≤ a'.val := by
  have h' := (stdOrd_mk Negotiator.two t (some a) (some a.rev) (some a') (some a'.rev)).1 h
  have c1 : xcat Negotiator.two t (some a) = 2 := xcat_two_of_le ha
  have c2 : xcat Negotiator.two t (some a') = 2 := xcat_two_of_le ha'
  have e1 : pscore Negotiator.two (some a.rev) = m - (a.val + 1) + 1 := by
    simp only [pscore, Fin.val_rev]
  have e2 : pscore Negotiator.two (some a'.rev) = m - (a'.val + 1) + 1 := by
    simp only [pscore, Fin.val_rev]
  have e3 : pscore Negotiator.two (some a) = a.val + 1 := rfl
  have e4 : pscore Negotiator.two (some a') = a'.val + 1 := rfl
  have := a.isLt
  have := a'.isLt
  omega

/-- Column comparison (negotiator 1 misreports from row `ℓ` to row `ℓ'`). -/
lemma col_cmp {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f) {ℓ ℓ' j a a' : Fin m}
    (ha : a.val ≤ ℓ.val) (ha' : a'.val ≤ ℓ.val)
    (hf : f ℓ j = logrollBundle a) (hf' : f ℓ' j = logrollBundle a') : a'.val ≤ a.val := by
  have h : stdOrd Negotiator.one ℓ (f ℓ j) (f ℓ' j) :=
    hSP.1 ℓ ℓ' j (stdOrd Negotiator.one ℓ) (stdOrd_consistent Negotiator.one ℓ)
  rw [hf, hf'] at h
  exact lb_one ha ha' h

/-- Row comparison (negotiator 2 misreports from column `j` to column `j'`). -/
lemma row_cmp {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f) {ℓ j j' a a' : Fin m}
    (ha : j.val ≤ a.val) (ha' : j.val ≤ a'.val)
    (hf : f ℓ j = logrollBundle a) (hf' : f ℓ j' = logrollBundle a') : a.val ≤ a'.val := by
  have h : stdOrd Negotiator.two j (f ℓ j) (f ℓ j') :=
    hSP.2 ℓ j j' (stdOrd Negotiator.two j) (stdOrd_consistent Negotiator.two j)
  rw [hf, hf'] at h
  exact lb_two ha ha' h

/-- If `f_{ℓ,j} = b_c` and `c` lies in a sub-interval `[j', ℓ']` of `[j, ℓ]`, then also
`f_{ℓ',j'} = b_c` (first move up the column, then along the row). -/
lemma alpha_cons {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f)
    (hval : ∀ j ℓ : Fin m, j.val ≤ ℓ.val →
      ∃ k : Fin m, j.val ≤ k.val ∧ k.val ≤ ℓ.val ∧ f ℓ j = logrollBundle k)
    {j j' ℓ ℓ' c : Fin m} (h1 : j.val ≤ j'.val) (h3 : ℓ'.val ≤ ℓ.val)
    (hc1 : j'.val ≤ c.val) (hc2 : c.val ≤ ℓ'.val) (hf : f ℓ j = logrollBundle c) :
    f ℓ' j' = logrollBundle c := by
  obtain ⟨d, hd1, hd2, hfd⟩ := hval j ℓ' (by omega)
  have e1 := col_cmp hSP (ℓ := ℓ) (ℓ' := ℓ') (j := j) (by omega) (by omega) hf hfd
  have e2 := col_cmp hSP (ℓ := ℓ') (ℓ' := ℓ) (j := j) (by omega) (by omega) hfd hf
  have hdc : d = c := Fin.ext (by omega)
  rw [hdc] at hfd
  obtain ⟨e, he1, he2, hfe⟩ := hval j' ℓ' (by omega)
  have e3 := row_cmp hSP (ℓ := ℓ') (j := j) (j' := j') (by omega) (by omega) hfd hfe
  have e4 := row_cmp hSP (ℓ := ℓ') (j := j') (j' := j) (by omega) (by omega) hfe hfd
  have hec : e = c := Fin.ext (by omega)
  rw [← hec]
  exact hfe

/-! ### The induced strict partial order on indices and a linear extension -/

/-- `Tch f a b`: the bundle `b_a` is selected at some cell `(ℓ, j)`, `j ≤ ℓ`, whose index interval
`[j, ℓ]` contains `b` (so `b_a` beats `b_b`). -/
def Tch {m : ℕ} (f : MediationRule m) (a b : Fin m) : Prop :=
  a ≠ b ∧ ∃ j ℓ : Fin m, j.val ≤ ℓ.val ∧ f ℓ j = logrollBundle a ∧ j.val ≤ b.val ∧ b.val ≤ ℓ.val

lemma tch_irrefl {m : ℕ} (f : MediationRule m) (a : Fin m) : ¬ Tch f a a := fun h => h.1 rfl

lemma exists_min {m : ℕ} (a b : Fin m) :
    ∃ c : Fin m, c.val ≤ a.val ∧ c.val ≤ b.val ∧ (c.val = a.val ∨ c.val = b.val) := by
  rcases le_total a.val b.val with h | h
  · exact ⟨a, le_rfl, h, Or.inl rfl⟩
  · exact ⟨b, h, le_rfl, Or.inr rfl⟩

lemma exists_max {m : ℕ} (a b : Fin m) :
    ∃ c : Fin m, a.val ≤ c.val ∧ b.val ≤ c.val ∧ (c.val = a.val ∨ c.val = b.val) := by
  rcases le_total a.val b.val with h | h
  · exact ⟨b, h, le_rfl, Or.inr rfl⟩
  · exact ⟨a, le_rfl, h, Or.inl rfl⟩

/-- `Tch f` is transitive: the union of two overlapping intervals is the interval of the cell
`(max ℓ₁ ℓ₂, min j₁ j₂)`, whose value lies in one of them. -/
lemma tch_trans {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f)
    (hval : ∀ j ℓ : Fin m, j.val ≤ ℓ.val →
      ∃ k : Fin m, j.val ≤ k.val ∧ k.val ≤ ℓ.val ∧ f ℓ j = logrollBundle k)
    {a b c : Fin m} (hab : Tch f a b) (hbc : Tch f b c) : Tch f a c := by
  obtain ⟨hne1, j1, ℓ1, hjl1, hf1, hb1, hb2⟩ := hab
  obtain ⟨-, j2, ℓ2, hjl2, hf2, hc1, hc2⟩ := hbc
  obtain ⟨b', hb1', hb2', hfb'⟩ := hval j2 ℓ2 hjl2
  have hbb : b' = b := lb_inj (hfb'.symm.trans hf2)
  rw [hbb] at hb1' hb2'
  obtain ⟨J, hJ1, hJ2, hJ⟩ := exists_min j1 j2
  obtain ⟨L, hL1, hL2, hL⟩ := exists_max ℓ1 ℓ2
  obtain ⟨d, hd1, hd2, hfd⟩ := hval J L (by omega)
  have hd : (j1.val ≤ d.val ∧ d.val ≤ ℓ1.val) ∨ (j2.val ≤ d.val ∧ d.val ≤ ℓ2.val) := by
    omega
  rcases hd with ⟨hd3, hd4⟩ | ⟨hd3, hd4⟩
  · have h1 := alpha_cons hSP hval hJ1 hL1 hd3 hd4 hfd
    have hda : d = a := lb_inj (h1.symm.trans hf1)
    rw [hda] at hfd
    refine ⟨?_, J, L, by omega, hfd, by omega, by omega⟩
    intro hac
    rw [hac] at hfd
    have h2 := alpha_cons hSP hval hJ2 hL2 hc1 hc2 hfd
    exact hne1 (hac.trans (lb_inj (h2.symm.trans hf2)))
  · have h2 := alpha_cons hSP hval hJ2 hL2 hd3 hd4 hfd
    have hdb : d = b := lb_inj (h2.symm.trans hf2)
    rw [hdb] at hfd
    have h1 := alpha_cons hSP hval hJ1 hL1 hb1 hb2 hfd
    exact absurd (lb_inj (h1.symm.trans hf1)) (Ne.symm hne1)

open Classical in
/-- The number of indices strictly `T`-above `b`. -/
noncomputable def depthT {m : ℕ} (T : Fin m → Fin m → Prop) (b : Fin m) : ℕ :=
  (Finset.univ.filter (fun a => T a b)).card

lemma depthT_lt {m : ℕ} {T : Fin m → Fin m → Prop} (hirr : ∀ a, ¬ T a a)
    (htr : ∀ a b c, T a b → T b c → T a c) {a b : Fin m} (hab : T a b) :
    depthT T a < depthT T b := by
  unfold depthT
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hab
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hirr a
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact htr x a b hx hab

/-- Linear extension of `T`: compare depths, break ties by index. -/
def lexDepth {m : ℕ} (T : Fin m → Fin m → Prop) (a b : Fin m) : Prop :=
  depthT T a < depthT T b ∨ (depthT T a = depthT T b ∧ a.val < b.val)

lemma lexDepth_iff {m : ℕ} (T : Fin m → Fin m → Prop) (a b : Fin m) :
    lexDepth T a b ↔ (depthT T a < depthT T b ∨ (depthT T a = depthT T b ∧ a.val < b.val)) :=
  Iff.rfl

lemma lexDepth_irrefl {m : ℕ} (T : Fin m → Fin m → Prop) (a : Fin m) : ¬ lexDepth T a a := by
  rw [lexDepth_iff]
  omega

lemma lexDepth_trans {m : ℕ} (T : Fin m → Fin m → Prop) {a b c : Fin m}
    (h1 : lexDepth T a b) (h2 : lexDepth T b c) : lexDepth T a c := by
  rw [lexDepth_iff] at h1 h2 ⊢
  omega

lemma lexDepth_tri {m : ℕ} (T : Fin m → Fin m → Prop) {a b : Fin m}
    (h1 : ¬ lexDepth T a b) (h2 : ¬ lexDepth T b a) : a = b := by
  rw [lexDepth_iff] at h1 h2
  exact Fin.ext (by omega)

/-- The index of a logrolling bundle. -/
noncomputable def idxB {m : ℕ} (x : logrollBundles m) : Fin m :=
  Classical.choose (show ∃ k, logrollBundle k = x.1 from x.2)

lemma idxB_spec {m : ℕ} (x : logrollBundles m) : logrollBundle (idxB x) = x.1 :=
  Classical.choose_spec (show ∃ k, logrollBundle k = x.1 from x.2)

/-- The precedence order on `B`. -/
noncomputable def precOf {m : ℕ} (f : MediationRule m) (x y : logrollBundles m) : Prop :=
  lexDepth (Tch f) (idxB x) (idxB y)

end MIMPrecOrder

open MIMPrecOrder in
theorem solution {m : ℕ} (hm : 2 ≤ m) (f : MediationRule m) (hE : Efficient f)
    (hIR : IndividuallyRational f) (hSP : StrategyProof f) :
    ∃ prec : logrollBundles m → logrollBundles m → Prop,
      IsStrictTotalOrder (logrollBundles m) prec ∧
        (∀ a b : logrollBundles m, derivedPrec f a b → prec a b) ∧
        AdjacencyClause f prec := by
  have hdiag : ∀ k : Fin m, f k k = logrollBundle k := diag_eq hE hIR hSP
  have hval : ∀ j ℓ : Fin m, j.val ≤ ℓ.val →
      ∃ k : Fin m, j.val ≤ k.val ∧ k.val ≤ ℓ.val ∧ f ℓ j = logrollBundle k :=
    fun j ℓ h => below_vals hSP hdiag (ℓ.val - j.val) j ℓ (by omega)
  have hlt : ∀ a b : Fin m, Tch f a b → lexDepth (Tch f) a b := fun a b h =>
    Or.inl (depthT_lt (tch_irrefl f) (fun _ _ _ h1 h2 => tch_trans hSP hval h1 h2) h)
  -- `▷_f` is contained in the order.
  have hsub : ∀ a b : logrollBundles m, derivedPrec f a b → precOf f a b := by
    intro a b hab
    obtain ⟨hne, ℓ, j, p, q, hjl, hp, hq, hnb, hfl⟩ := hab
    rw [Fin.lt_def] at hjl
    apply hlt
    refine ⟨?_, j, ℓ, by omega, hfl.trans (idxB_spec a).symm, ?_⟩
    · intro h
      apply hne
      apply Subtype.ext
      rw [← idxB_spec a, ← idxB_spec b, h]
    · obtain ⟨α, hα1, hα2, hfa⟩ := hval j p (by omega)
      obtain ⟨β, hβ1, hβ2, hfb⟩ := hval q ℓ (by omega)
      rcases hnb with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hβb : β = idxB b := lb_inj (hfb.symm.trans (h2.trans (idxB_spec b).symm))
        rw [← hβb]
        omega
      · have hαb : α = idxB b := lb_inj (hfa.symm.trans (h1.trans (idxB_spec b).symm))
        rw [← hαb]
        omega
  refine ⟨precOf f, ?_, hsub, ?_⟩
  · exact
      { trichotomous := fun x y h1 h2 => Subtype.ext ((idxB_spec x).symm.trans
          ((congrArg logrollBundle (lexDepth_tri (Tch f) h1 h2)).trans (idxB_spec y)))
        irrefl := fun x h => lexDepth_irrefl (Tch f) (idxB x) h
        trans := fun _ _ _ h1 h2 => lexDepth_trans (Tch f) h1 h2 }
  · -- Clause (iii).
    intro ℓ j p q hjl hp hq
    rw [Fin.lt_def] at hjl
    obtain ⟨α, hα1, hα2, hfa⟩ := hval j p (by omega)
    obtain ⟨β, hβ1, hβ2, hfb⟩ := hval q ℓ (by omega)
    obtain ⟨hor, -⟩ := cell_step hSP hp hq hα1 hα2 hβ1 hβ2 hfa hfb
    refine ⟨⟨logrollBundle α, Set.mem_range_self α⟩, ⟨logrollBundle β, Set.mem_range_self β⟩,
      hfa, hfb, hor, ?_, ?_⟩
    · intro hAB
      rcases hor with h | h
      · exact h
      · by_cases hαβ : α = β
        · subst hαβ
          exact h
        · exfalso
          have hBA := hsub ⟨logrollBundle β, Set.mem_range_self β⟩
            ⟨logrollBundle α, Set.mem_range_self α⟩
            ⟨fun hc => hαβ (lb_inj (congrArg Subtype.val hc)).symm,
              ℓ, j, p, q, Fin.lt_def.2 hjl, hp, hq, Or.inr ⟨hfa, hfb⟩, h⟩
          exact lexDepth_irrefl (Tch f) _ (lexDepth_trans (Tch f) hAB hBA)
    · intro hAB
      rcases hor with h | h
      · by_cases hαβ : α = β
        · subst hαβ
          exact h
        · exfalso
          exact hAB (hsub ⟨logrollBundle α, Set.mem_range_self α⟩
            ⟨logrollBundle β, Set.mem_range_self β⟩
            ⟨fun hc => hαβ (lb_inj (congrArg Subtype.val hc)),
              ℓ, j, p, q, Fin.lt_def.2 hjl, hp, hq, Or.inl ⟨hfa, hfb⟩, h⟩)
      · exact h
