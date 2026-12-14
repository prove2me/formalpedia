-- Prove2me | solution 2 for UnitalMIP.tensorPow_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:48.018015+00:00
-- url     : https://prove2.me/submissions/087d6858-7043-4075-b89d-666d37643368

import Mathlib
import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder
theorem solution {dA dB : Type}
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) : (tensorPow ψ n)ᵀ = tensorPow ψᵀ n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tensorPow; first | rfl | omega | ring | norm_num | simp_all | grind)
