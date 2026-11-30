-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_mem_degreeLT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:59.22655+00:00
-- url     : https://prove2.me/submissions/a5fb3598-11c6-48b0-a8ff-7a7d670616f6

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_8e.hex_64.Thm_Nikodym_LowerBound_natDegree_lineRes_le
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {f : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) :
    lineRes b v f ∈ Polynomial.degreeLT K (t + 1) := by
  rw [Polynomial.mem_degreeLT]
  refine (Polynomial.degree_le_of_natDegree_le
    ((natDegree_lineRes_le b v f).trans (mem_restrictTotalDegree_iff.mp hf))).trans_lt ?_
  exact_mod_cast Nat.lt_succ_self t
end Nikodym.LowerBound
