-- Prove2me | solution 1 for Nikodym.LowerBound.choose_add_le_choose_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:00.158141+00:00
-- url     : https://prove2.me/submissions/00701f37-b9ea-46a9-827f-e1f340e34f8b

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {a b : ℕ} (t : ℕ) (h : a ≤ b) :
    (t + a).choose a ≤ (t + b).choose b := by
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose t (by omega)
end Nikodym.LowerBound
