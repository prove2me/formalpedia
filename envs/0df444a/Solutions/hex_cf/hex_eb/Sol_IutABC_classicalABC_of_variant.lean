-- Prove2me | solution 1 for IutABC.classicalABC_of_variant
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T08:36:44.979485+00:00
-- url     : https://prove2.me/submissions/6db68ead-915e-4f14-9a3e-3c0cd2e62553

import Mathlib
import Definitions.hex_0c.hex_f1.Def_ABC_Statements
import Theorems.hex_49.hex_b9.Thm_ABC_Conjecture__49b98b

open scoped BigOperators

/-!
`IutABC.classicalABC_of_variant` (cfebb16e) reduced to `ABC_Conjecture` (49b98bd9, proved).

The conclusion `ClassicalABC` does not use the variant hypothesis `h312` at all: it is derived
directly from `ABC_Conjecture` (the finite form), and the parameters `Θ`, `concreteVariantData`,
`h312` are simply ignored.  `ABC_Conjecture` is the finite form: for each `ε > 0` only finitely many abc triples satisfy
`rad(abc)^(1+ε) < c`.  From finiteness we pass to the uniform statement `ClassicalABC`:
the finitely many exceptional triples are absorbed into one constant `C`, and the remaining
triples satisfy `c ≤ rad(abc)^(1+ε)` directly; taking `C ≥ 1` covers both cases because
`rad(abc) ≥ 1`.  The radical is the same product of prime divisors in both statements.
-/

private lemma pairwise_of_three {a b c : ℕ} (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c)
    (hac : Nat.Coprime a c) : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

private lemma classicalABC_of_ABC_Conjecture : IutABC.ClassicalABC := by
  intro ε hε
  classical
  let F : Set (ℕ × ℕ × ℕ) :=
    {abc : ℕ × ℕ × ℕ |
      0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
      ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
      abc.1 + abc.2.1 = abc.2.2 ∧
      (radicalDM (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}
  have hF : F.Finite := ABC_Conjecture ε hε
  refine ⟨max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ), ?_⟩
  intro a b c ha hb hab hsum
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by
    rw [← hsum, Nat.add_comm]
    exact (Nat.coprime_add_self_right).mpr hab
  have hbc : Nat.Coprime b c := by
    rw [← hsum]
    exact (Nat.coprime_add_self_right).mpr (Nat.coprime_comm.mp hab)
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := pairwise_of_three hab hbc hac
  -- `rad(abc) ≥ 1`, hence `rad(abc)^(1+ε) ≥ 1`
  have hradN : 1 ≤ radicalDM (a * b * c) := by
    unfold radicalDM
    apply Finset.one_le_prod'
    intro p hp
    exact le_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt
  have hradR : (1 : ℝ) ≤ (radicalDM (a * b * c) : ℝ) := by exact_mod_cast hradN
  have hpow : (1 : ℝ) ≤ (radicalDM (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hradR (by linarith)
  have hC : (1 : ℝ) ≤ max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) :=
    le_max_left _ _
  have key : (c : ℝ) ≤
      max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) *
        (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := by
    by_cases hlt : (radicalDM (a * b * c) : ℝ) ^ (1 + ε) < c
    · have hmem : (a, b, c) ∈ F := by
        simp only [F, Set.mem_setOf_eq]
        exact ⟨ha, hb, hc, hpair, hsum, hlt⟩
      have hle : c ≤ hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) := by
        have hmem' : (a, b, c) ∈ hF.toFinset := hF.mem_toFinset.mpr hmem
        have := Finset.le_sup (s := hF.toFinset) (f := fun t : ℕ × ℕ × ℕ => t.2.2) hmem'
        simpa using this
      have hleR : (c : ℝ) ≤
          ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hs : ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) ≤
          max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) :=
        le_max_right _ _
      calc (c : ℝ) ≤ max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) :=
            le_trans hleR hs
        _ = max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) * 1 :=
            (mul_one _).symm
        _ ≤ max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) *
              (radicalDM (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one hC)
    · have hle : (c : ℝ) ≤ (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := le_of_not_gt hlt
      calc (c : ℝ) ≤ (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := hle
        _ = 1 * (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := (one_mul _).symm
        _ ≤ max 1 ((hF.toFinset.sup (fun t : ℕ × ℕ × ℕ => t.2.2) : ℕ) : ℝ) *
              (radicalDM (a * b * c) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hC (le_trans zero_le_one hpow)
  have hrad_eq : UniqueFactorizationMonoid.radical (a * b * c) = radicalDM (a * b * c) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [hrad_eq]
  exact key

theorem solution (Θ : Type) (concreteVariantData : Θ → IutABC.Corollary312VariantData)
    (h312 : ∀ D : Θ, IutABC.Corollary312Variant (concreteVariantData D)) :
    IutABC.ClassicalABC :=
  classicalABC_of_ABC_Conjecture
