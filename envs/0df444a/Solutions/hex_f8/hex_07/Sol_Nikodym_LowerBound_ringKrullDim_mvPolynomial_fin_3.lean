-- Prove2me | solution 3 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:06.642563+00:00
-- url     : https://prove2.me/submissions/154deb8e-f4f0-481e-8fc4-83e8570d2ea1

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
theorem solution :
    ringKrullDim (MvPolynomial (Fin d) K) = (d : WithBot ℕ∞) := by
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
  | (try unfold WithBot; first | rfl | omega | ring | norm_num | simp_all | grind)
