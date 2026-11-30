-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_anti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:16:58.425478+00:00
-- url     : https://prove2.me/submissions/60c2614c-1210-4ec7-91b9-e4045d6a2829

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I J : Ideal (MvPolynomial (Fin d) K)} (hIJ : I ≤ J) (hJ : J ≠ ⊤) :
    quotDim J ≤ quotDim I := by
  have hI : I ≠ ⊤ := fun h ↦ hJ (top_le_iff.mp (h ▸ hIJ))
  have h := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ)
  rw [← coe_quotDim I hI, ← coe_quotDim J hJ] at h
  exact_mod_cast h
end Nikodym.LowerBound
