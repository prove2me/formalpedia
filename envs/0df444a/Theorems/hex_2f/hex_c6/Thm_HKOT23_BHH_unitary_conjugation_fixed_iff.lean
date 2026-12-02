-- Prove2me | Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
-- name    : HKOT23.BHH.unitary_conjugation_fixed_iff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:24.481884+00:00
-- url     : https://prove2.me/theorems/2fc6d77c-145f-520b-9c41-15af293e5247
-- title:
--   Unitary conjugation fixes a matrix exactly when the matrices commute
-- statement:
--   Let $I$ be a finite set, let $A\in M_I(\mathbb C)$ be unitary, and let $M\in M_I(\mathbb C)$ be arbitrary. Then
--   $$AMA^*=M\quad\Longleftrightarrow\quad AM=MA.$$
--
--   This elementary equivalence converts fixed vectors of a vectorized unitary conjugation representation into a matrix commutant condition.
-- source:
--   Local proved source: [Solutions/HKOT23BHHMomentVectorization.lean, lines 83–99](/home/krivi/internship/lean/Solutions/HKOT23BHHMomentVectorization.lean:83) (source module Solutions.HKOT23BHHMomentVectorization). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.unitary_conjugation_fixed_iff {I : Type*} [Fintype I] [DecidableEq I]
    (A M : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    A*M*A.conjTranspose=M ↔ A*M=M*A := by sorry
