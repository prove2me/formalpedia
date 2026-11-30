-- Prove2me | solution 1 for Nikodym.LowerBound.mem_restrictTotalDegree_iff_forall_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:44:58.162078+00:00
-- url     : https://prove2.me/submissions/e9ac727e-845b-4dcd-9218-d8d0a263ab08

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ ∀ α ∈ f.support, α.degree ≤ t := by
  rw [mem_restrictTotalDegree_iff, totalDegree, Finset.sup_le_iff]
  rfl
end Nikodym.LowerBound
