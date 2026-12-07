-- Prove2me | solution 2 for BN.lambda1_eq_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:07.247689+00:00
-- url     : https://prove2.me/submissions/9a1e196c-f944-46b6-ba0c-4cd1d98fe3c5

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
