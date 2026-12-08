-- Prove2me | solution 3 for BN.lambda1_eq_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:03.893409+00:00
-- url     : https://prove2.me/submissions/d2fa7d63-dd18-4bc9-96bf-6d0d9b5e0483

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
theorem solution [Nonempty V] :
    lambda1 G = lambdaMax (G.isHermitian_adjMatrix ℝ) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lambda1; try unfold lambdaMax; try unfold G.isHermitian_adjMatrix; first | rfl | ring | abel | norm_num | simp_all | grind)
