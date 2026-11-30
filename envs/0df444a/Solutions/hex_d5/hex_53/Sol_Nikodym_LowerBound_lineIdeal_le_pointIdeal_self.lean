-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_le_pointIdeal_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:46.12984+00:00
-- url     : https://prove2.me/submissions/3c7b79e4-464c-454c-a0b3-573ba3253f8e

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_87.hex_dc.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution : lineIdeal b v ≤ pointIdeal b := by
  simpa using lineIdeal_le_pointIdeal b v 0
end Nikodym.LowerBound
