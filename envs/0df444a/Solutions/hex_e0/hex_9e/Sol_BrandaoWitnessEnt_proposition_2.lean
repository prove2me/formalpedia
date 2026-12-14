-- Prove2me | solution 1 for BrandaoWitnessEnt.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:09.572666+00:00
-- url     : https://prove2.me/submissions/be77601f-7c0f-4222-9d13-f041f7c3651d

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix BrandaoWitnessEnt
open scoped ComplexOrder Kronecker

theorem solution {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (C : Set (Op d))
    (hC : IsCompact ({W : Op d | IsRWitness r W} ∩ C)) {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ρ : Fin N → Op d)
    (hρ : ∀ i, (ρ i).IsHermitian) :
    witnessedEnt r C (∑ i, p i • ρ i) ≤ ∑ i, p i * witnessedEnt r C (ρ i) := by
  let M := {W : Op d | IsRWitness r W} ∩ C
  change witnessedEntOf M (∑ i, p i • ρ i) ≤ ∑ i, p i * witnessedEntOf M (ρ i)
  rcases Set.eq_empty_or_nonempty M with hM | hM
  · simp [witnessedEntOf, hM, Real.sInf_empty]
  refine max_le (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (le_max_left _ _)) ?_
  apply neg_le.mpr
  apply le_csInf (hM.image _)
  rintro _ ⟨W, hW, rfl⟩
  apply neg_le.mpr
  simp only [expect, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_neg_distrib, ← mul_neg]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
  have hc : Continuous (fun V : Op d => expect V (ρ i)) := by
    unfold expect
    fun_prop
  have hmin : sInf ((fun V => expect V (ρ i)) '' M) ≤ expect W (ρ i) :=
    csInf_le (hC.image hc).bddBelow (Set.mem_image_of_mem _ hW)
  exact (neg_le_neg hmin).trans (le_max_right _ _)
