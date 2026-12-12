-- Prove2me | solution 1 for QDriftCompiler.eq_B4
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T01:32:41.452503+00:00
-- url     : https://prove2.me/submissions/b24e4ea3-e1d6-4fdb-af39-e21dcf30312c

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal
open QDriftCompiler QAlgorithms

noncomputable section

theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    liouvillian (hamiltonian h Hs) = ∑ j, (h j : ℂ) • liouvillian (Hs j) := by
  unfold liouvillian hamiltonian
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> rw [mul_comm]
