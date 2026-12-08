-- Prove2me | solution 1 for QaryBPQM.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:04:06.333023+00:00
-- url     : https://prove2.me/submissions/fd907696-a7a8-4d1b-a054-5f86cccf5a44

import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

/- Solution for QaryBPQM.lemma_6 (Mandal, Pfister, arXiv:2601.21330v1). Root-of-unity lemmas reused from our accepted batch-19 proof of lemma_5. -/

namespace QaryBPQM
open Finset

lemma qb_rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma qb_prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma qb_rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [qb_rou_eq, qb_rou_eq, qb_rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (qb_prim q).pow_eq_one).symm

lemma qb_rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [qb_rou_eq, ZMod.val_zero, pow_zero]

lemma qb_rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [qb_rou_eq]
  intro h
  have hdvd := (qb_prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [qb_rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, qb_rou_add]

lemma qb_sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [qb_rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact qb_rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this




open QaryBPQM Finset
open scoped Kronecker Matrix InnerProductSpace
open scoped InnerProductSpace

theorem qb_lemma_6 {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) : ∑ u : ZMod q, lam u = q := by
  have hC : ((∑ u : ZMod q, lam u : ℝ) : ℂ) = (q : ℂ) := by
    have hl : ∀ m, ((lam m : ℝ) : ℂ) = eigenList (gram ψ) m := hlam
    push_cast
    simp only [hl, eigenList]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, qb_sum_rou]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h00 : gram ψ 0 0 = 1 := by
      simp only [gram]
      rw [inner_self_eq_norm_sq_to_K, hψ.1 0]
      simp
    rw [h00, one_mul]
  exact_mod_cast hC

end QaryBPQM


theorem solution {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : QaryBPQM.IsSymPSC ψ)
    (hlam : QaryBPQM.HasEigenList ψ lam) : ∑ u : ZMod q, lam u = q :=
  QaryBPQM.qb_lemma_6 ψ lam hψ hlam
