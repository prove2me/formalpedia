-- Prove2me | solution 1 for BN.F_adjMatrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:25:41.023437+00:00
-- url     : https://prove2.me/submissions/db2e6f62-3644-420d-932e-0d15dc89a294

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_9c.hex_67.Thm_BN_lambda2_eq_lambdaSecond
import Theorems.hex_d0.hex_aa.Thm_BN_lambda1_eq_lambdaMax
import Theorems.hex_a9.hex_c6.Thm_BN_lambda2_nonneg
import Theorems.hex_88.hex_e7.Thm_BN_lambdaSecond_le_lambdaMax
import Theorems.hex_14.hex_69.Thm_BN_F_eq
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution [Nontrivial V] (hG : G ≠ ⊤) :
    F (G.isHermitian_adjMatrix ℝ) = lambda1 G ^ 2 + lambda2 G ^ 2 := by
  let hA := G.isHermitian_adjMatrix ℝ
  have h2 : 0 ≤ lambdaSecond hA := by
    simpa [lambda2_eq_lambdaSecond] using lambda2_nonneg G hG
  have h1 : lambdaSecond hA ≤ lambdaMax hA := lambdaSecond_le_lambdaMax hA
  rw [F_eq, lambda1_eq_lambdaMax, lambda2_eq_lambdaSecond, max_eq_left (h2.trans h1),
    max_eq_left h2]
end BN
