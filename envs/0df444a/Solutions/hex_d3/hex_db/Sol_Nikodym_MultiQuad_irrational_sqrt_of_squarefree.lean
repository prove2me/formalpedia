-- Prove2me | solution 1 for Nikodym.MultiQuad.irrational_sqrt_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:59:45.043745+00:00
-- url     : https://prove2.me/submissions/04488841-7bfb-432d-afad-78f787b222eb

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_58.hex_ef.Thm_Nikodym_MultiQuad_not_isSquare_of_squarefree

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {r : ℕ} (hr1 : 1 < r) (hsq : Squarefree r) :
    Irrational (Real.sqrt r) :=
  irrational_sqrt_natCast_iff.2 (not_isSquare_of_squarefree hr1 hsq)
end Nikodym.MultiQuad
