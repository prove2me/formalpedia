-- Prove2me | Theorems.hex_06.hex_b1.Thm_HKOT23_BHH_finite_dyadic_gap_amplification
-- name    : HKOT23.BHH.finite_dyadic_gap_amplification
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:23:57.621073+00:00
-- url     : https://prove2.me/theorems/06b12262-1c69-5e3b-b7c8-755f290405b3
-- title:
--   Uniform-bit sampling preserves and amplifies a known gap
-- statement:
--   Let T(i) be finitely many norm-at-most-one elements of a real normed algebra, with probability weights w. Suppose every T(i) fixes an idempotent P on both sides, and the weighted average is within 1−g of P for g>0. There is a sampler from s uniform bits, with s the natural ceiling of log(4|I|/g)/log 2, whose average F is within 1−g/2 of P. For every ε>0 and n with log(1/ε)≤(n+1)g/2, its power F^(n+1) is within ε of P. This provides existence of a finite sampler, not a circuit-size bound or a proof of the initial gap.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Mathlib
import Theorems.hex_60.hex_57.Thm_HKOT23_BHH_dyadic_seed_gap_budget
import Theorems.hex_7b.hex_70.Thm_HKOT23_BHH_finite_uniform_gap_amplification
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_dyadic_gap_amplification {I R : Type*} [Fintype I] [Nonempty I]
    [NormedRing R] [NormedAlgebra ℝ R]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → R) (hT : ∀ i, ‖T i‖ ≤ 1) (P : R)
    (hTP : ∀ i, T i*P=P) (hPT : ∀ i, P*T i=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : 0 < gap) (hmodel : ‖(∑ i, w i • T i)-P‖ ≤ 1-gap) :
    let s := ⌈Real.log (4*(Fintype.card I:ℝ)/gap)/Real.log 2⌉₊
    ∃ sample : QAlgorithms.Qubits s → I,
      let F := (1/((2^s:ℕ):ℝ)) • ∑ r : QAlgorithms.Qubits s, T (sample r)
      ‖F-P‖ ≤ 1-gap/2 ∧
      ∀ eps : ℝ, 0 < eps → ∀ n : ℕ,
        Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*(gap/2) → ‖F^(n+1)-P‖ ≤ eps := by sorry
