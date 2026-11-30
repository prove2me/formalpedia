-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_eq_cum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:10:10.243416+00:00
-- url     : https://prove2.me/submissions/8ee7e1b3-71b4-46a0-8b9d-0343ec8cf82e

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_b3.hex_79.Thm_Nikodym_LowerBound_hilbert_eq_sum_layerCard


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t = cum (standardSet I) t :=
  hilbert_eq_sum_layerCard I t
end Nikodym.LowerBound
