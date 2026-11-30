-- Prove2me | solution 1 for mme_dwz_square_equation25_table2_below
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-26T14:47:20.234174+00:00
-- url     : https://prove2.me/submissions/f8779a77-23df-4a6d-9b33-bbb8a5063ad1

import Definitions.hex_63.hex_88.Def_mme_dwz_square_data
import Definitions.hex_b5.hex_61.Def_mme_CW_tensor
import Definitions.hex_c5.hex_7e.Def_mme_six_symmetrized_tau_value
import Theorems.hex_c2.hex_bb.Thm_mme_dwz_square_equation25_cofinal_finite_extraction
import Theorems.hex_7d.hex_82.Thm_mme_HasTauValueAtLeast_of_cofinal_finite_extractions

open MME BigOperators Filter
open MME.DWZSquare

universe u

set_option autoImplicit false

theorem solution
    {K : Type u} [Field K]
    (tau : ℝ) (htau : 2 ≤ 3 * tau)
    (V : ℝ) (hV : 0 ≤ V) (hVlt : V < squareRate tau) :
    HasSixSymmetricTauValueAtLeast
      (TensorObj.kron (CWObj K 6) (CWObj K 6)) tau V := by
  unfold HasSixSymmetricTauValueAtLeast
  obtain ⟨s, loss, hs, hloss, hextract⟩ :=
    mme_dwz_square_equation25_cofinal_finite_extraction
      (K := K) tau htau V hV hVlt
  exact mme_HasTauValueAtLeast_of_cofinal_finite_extractions
    (sixSymmetrization (TensorObj.kron (CWObj K 6) (CWObj K 6)))
    tau (V ^ (6 : ℕ)) (pow_nonneg hV 6)
    s hs loss hloss hextract
