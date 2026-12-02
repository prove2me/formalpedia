-- Prove2me | solution 1 for MultiIssueMediation.adjacent_strategyProof
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-01T09:38:48.83664+00:00
-- url     : https://prove2.me/submissions/034a9131-402d-4f62-8c74-3058374e0e73

import Mathlib
import Definitions.hex_c0.hex_e2.Def_MultiIssueMediation_AdjacentRule

open MultiIssueMediation

namespace MIMAdjacentSP

/-- The logrolling bundle `b_k` as an element of `B`. -/
def lb {m : ℕ} (k : Fin m) : logrollBundles m := ⟨logrollBundle k, Set.mem_range_self k⟩

lemma lb_injective {m : ℕ} {k k' : Fin m} (h : lb k = lb k') : k = k' := by
  have h' : logrollBundle k = logrollBundle k' := congrArg Subtype.val h
  simp only [logrollBundle, Prod.mk.injEq, Option.some.injEq] at h'
  exact h'.1

/-- Two indices that are each `prec`-least on a set containing the other coincide. -/
lemma eq_of_least {m : ℕ} {prec : logrollBundles m → logrollBundles m → Prop}
    (hprec : IsStrictTotalOrder (logrollBundles m) prec) {k k' : Fin m}
    (h1 : k = k' ∨ prec (lb k') (lb k)) (h2 : k' = k ∨ prec (lb k) (lb k')) : k = k' := by
  have := hprec
  rcases h1 with h1 | h1
  · exact h1
  rcases h2 with h2 | h2
  · exact h2.symm
  exact absurd (trans_of prec h1 h2) (irrefl_of prec _)

/-- Below the diagonal, an adjacent rule selects the `prec`-least logrolling bundle among
`b_j, …, b_ℓ` (induction on `ℓ - j`, using clauses (ii) and (iii)). -/
lemma least_below {m : ℕ} (f : MediationRule m)
    (prec : logrollBundles m → logrollBundles m → Prop)
    (hprec : IsStrictTotalOrder (logrollBundles m) prec)
    (hdiag : ∀ ℓ : Fin m, f ℓ ℓ = logrollBundle ℓ)
    (hadj : AdjacencyClause f prec) :
    ∀ d : ℕ, ∀ j ℓ : Fin m, ℓ.val = j.val + d →
      ∃ k : Fin m, j ≤ k ∧ k ≤ ℓ ∧ f ℓ j = logrollBundle k ∧
        ∀ i : Fin m, j ≤ i → i ≤ ℓ → i = k ∨ prec (lb k) (lb i) := by
  have := hprec
  intro d
  induction d with
  | zero =>
    intro j ℓ h
    have hjl : ℓ = j := Fin.ext (by simpa using h)
    subst hjl
    exact ⟨_, le_rfl, le_rfl, hdiag _, fun i h1 h2 => Or.inl (le_antisymm h2 h1)⟩
  | succ d ih =>
    intro j ℓ h
    have hℓm := ℓ.isLt
    let p : Fin m := ⟨ℓ.val - 1, by omega⟩
    let q : Fin m := ⟨j.val + 1, by omega⟩
    have hjl : j < ℓ := by rw [Fin.lt_def]; omega
    have hp : p.val + 1 = ℓ.val := show ℓ.val - 1 + 1 = ℓ.val by omega
    have hq : q.val = j.val + 1 := rfl
    obtain ⟨k1, hk1j, hk1p, hf1, hmin1⟩ := ih j p (show ℓ.val - 1 = j.val + d by omega)
    obtain ⟨k2, hk2q, hk2l, hf2, hmin2⟩ := ih q ℓ (show ℓ.val = j.val + 1 + d by omega)
    obtain ⟨a, b, ha, hb, -, hpa, hpb⟩ := hadj ℓ j p q hjl hp hq
    have ha' : a = lb k1 := Subtype.ext (ha.symm.trans hf1)
    have hb' : b = lb k2 := Subtype.ext (hb.symm.trans hf2)
    subst ha' hb'
    rw [Fin.le_iff_val_le_val] at hk1j hk1p hk2q hk2l
    by_cases hab : prec (lb k1) (lb k2)
    · refine ⟨k1, Fin.le_iff_val_le_val.2 hk1j, Fin.le_iff_val_le_val.2 (by omega), hpa hab, ?_⟩
      intro i hi1 hi2
      rw [Fin.le_iff_val_le_val] at hi1 hi2
      by_cases hip : i.val ≤ p.val
      · exact hmin1 i (Fin.le_iff_val_le_val.2 hi1) (Fin.le_iff_val_le_val.2 hip)
      · rcases hmin2 i (Fin.le_iff_val_le_val.2 (by omega)) (Fin.le_iff_val_le_val.2 hi2)
          with h' | h'
        · subst h'
          exact Or.inr hab
        · exact Or.inr (trans_of prec hab h')
    · refine ⟨k2, Fin.le_iff_val_le_val.2 (by omega), Fin.le_iff_val_le_val.2 hk2l, hpb hab, ?_⟩
      intro i hi1 hi2
      rw [Fin.le_iff_val_le_val] at hi1 hi2
      by_cases hiq : q.val ≤ i.val
      · exact hmin2 i (Fin.le_iff_val_le_val.2 hiq) (Fin.le_iff_val_le_val.2 hi2)
      · have hip : i ≤ p := Fin.le_iff_val_le_val.2 (by omega)
        rcases trichotomous_of prec (lb k1) (lb k2) with h' | h' | h'
        · exact absurd h' hab
        · have hk : k1 = k2 := lb_injective h'
          subst hk
          exact hmin1 i (Fin.le_iff_val_le_val.2 hi1) hip
        · rcases hmin1 i (Fin.le_iff_val_le_val.2 hi1) hip with h'' | h''
          · subst h''
            exact Or.inr h'
          · exact Or.inr (trans_of prec h' h'')

end MIMAdjacentSP

open MIMAdjacentSP in
theorem solution {m : ℕ} (hm : 2 ≤ m) (f : MediationRule m)
    (hf : IsAdjacentRule f) : StrategyProof f := by
  obtain ⟨y, hy, prec, hprec, habove, hdiag, hadj⟩ := hf
  have hleast := least_below f prec hprec hdiag hadj
  -- On or below the diagonal, `f ℓ j = b_k` with `k` the `prec`-least index in `[j, ℓ]`.
  have hbelow : ∀ j ℓ : Fin m, j ≤ ℓ → ∃ k : Fin m, j ≤ k ∧ k ≤ ℓ ∧
      f ℓ j = logrollBundle k ∧ ∀ i : Fin m, j ≤ i → i ≤ ℓ → i = k ∨ prec (lb k) (lb i) := by
    intro j ℓ hjl
    rw [Fin.le_iff_val_le_val] at hjl
    exact hleast (ℓ.val - j.val) j ℓ (by omega)
  have hrev : ∀ k : Fin m, (some k.rev : Option (Fin m)) ≠ none := fun _ => Option.some_ne_none _
  refine ⟨?_, ?_⟩
  · -- Negotiator 1: true row `ℓ`, reported row `ℓ'`, column `j`.
    intro ℓ ℓ' j R hR
    have hR' : IsConsistentOrdering Negotiator.one ℓ R := hR
    have hrefl : ∀ b, R b b := fun b => (hR'.complete b b).elim id id
    rcases lt_or_ge ℓ j with hlj | hjl
    · rw [habove ℓ j hlj]
      rcases lt_or_ge ℓ' j with hl'j | hjl'
      · rw [habove ℓ' j hl'j]
        exact hrefl _
      · obtain ⟨k', hjk', -, hf', -⟩ := hbelow j ℓ' hjl'
        rw [hf']
        -- `x_{k'}` with `k' ≥ j > ℓ` is unacceptable to type `ℓ`: deal breakers.
        exact hR'.dealBreakers none (some k') y (some k'.rev) hy (hrev k') (Or.inr rfl)
          (fun h => absurd (h : k' ≤ ℓ) (not_le.2 (lt_of_lt_of_le hlj hjk')))
          (Option.some_ne_none k').symm
    · obtain ⟨k, hjk, hkl, hf, hkmin⟩ := hbelow j ℓ hjl
      rw [hf]
      rcases lt_or_ge ℓ' j with hl'j | hjl'
      · rw [habove ℓ' j hl'j]
        -- `b_k` is acceptable and `o_X` is not: deal breakers.
        exact hR'.dealBreakers (some k) none (some k.rev) y (hrev k) hy
          (Or.inl (show k ≤ ℓ from hkl)) (fun h => h) (Option.some_ne_none k)
      · obtain ⟨k', hjk', hk'l', hf', hk'min⟩ := hbelow j ℓ' hjl'
        rw [hf']
        rcases lt_trichotomy k' k with hlt | heq | hgt
        · -- Logrolling: type `ℓ` weakly prefers `b_k` to `b_{k'}` when `k' < k ≤ ℓ`.
          exact hR'.logrolling (some k') (some k) (show k' ≤ ℓ from hlt.le.trans hkl)
            (show k ≤ ℓ from hkl) (show k' < k from hlt)
        · subst heq
          exact hrefl _
        · by_cases hk'l : k' ≤ ℓ
          · -- Impossible: both `k` and `k'` would be least on `[j, min ℓ ℓ']`.
            exfalso
            have := eq_of_least hprec (hk'min k hjk (hgt.le.trans hk'l')) (hkmin k' hjk' hk'l)
            exact absurd this (ne_of_lt hgt)
          · exact hR'.dealBreakers (some k) (some k') (some k.rev) (some k'.rev) (hrev k)
              (hrev k') (Or.inl (show k ≤ ℓ from hkl)) (fun h => hk'l (h : k' ≤ ℓ))
              (fun h => (ne_of_lt hgt) (Option.some.inj h))
  · -- Negotiator 2: row `ℓ`, true column `j`, reported column `j'`.
    intro ℓ j j' R hR
    have hR' : IsConsistentOrdering Negotiator.two j R := hR
    have hrefl : ∀ b, R b b := fun b => (hR'.complete b b).elim id id
    rcases lt_or_ge ℓ j with hlj | hjl
    · rw [habove ℓ j hlj]
      rcases lt_or_ge ℓ j' with hlj' | hj'l
      · rw [habove ℓ j' hlj']
        exact hrefl _
      · obtain ⟨k', -, hk'l, hf', -⟩ := hbelow j' ℓ hj'l
        rw [hf']
        exact hR'.dealBreakers none (some k') y (some k'.rev) hy (hrev k') (Or.inr rfl)
          (fun h => absurd (h : j ≤ k') (not_le.2 (lt_of_le_of_lt hk'l hlj)))
          (Option.some_ne_none k').symm
    · obtain ⟨k, hjk, hkl, hf, hkmin⟩ := hbelow j ℓ hjl
      rw [hf]
      rcases lt_or_ge ℓ j' with hlj' | hj'l
      · rw [habove ℓ j' hlj']
        exact hR'.dealBreakers (some k) none (some k.rev) y (hrev k) hy
          (Or.inl (show j ≤ k from hjk)) (fun h => h) (Option.some_ne_none k)
      · obtain ⟨k', hj'k', hk'l, hf', hk'min⟩ := hbelow j' ℓ hj'l
        rw [hf']
        rcases lt_trichotomy k k' with hlt | heq | hgt
        · -- Logrolling: type `j` weakly prefers `b_k` to `b_{k'}` when `j ≤ k < k'`.
          exact hR'.logrolling (some k') (some k) (show j ≤ k' from hjk.trans hlt.le)
            (show j ≤ k from hjk) (show k < k' from hlt)
        · subst heq
          exact hrefl _
        · by_cases hjk' : j ≤ k'
          · exfalso
            have := eq_of_least hprec (hk'min k (hj'k'.trans hgt.le) hkl) (hkmin k' hjk' hk'l)
            exact absurd this (ne_of_lt hgt).symm
          · exact hR'.dealBreakers (some k) (some k') (some k.rev) (some k'.rev) (hrev k)
              (hrev k') (Or.inl (show j ≤ k from hjk)) (fun h => hjk' (h : j ≤ k'))
              (fun h => (ne_of_lt hgt) (Option.some.inj h).symm)
