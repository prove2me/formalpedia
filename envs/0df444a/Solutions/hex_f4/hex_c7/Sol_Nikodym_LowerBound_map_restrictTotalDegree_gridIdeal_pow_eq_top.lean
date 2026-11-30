-- Prove2me | solution 1 for Nikodym.LowerBound.map_restrictTotalDegree_gridIdeal_pow_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:17:33.684659+00:00
-- url     : https://prove2.me/submissions/48cdf6da-c604-43f0-b9ae-b02b4645cd05

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_99.hex_8c.Thm_Nikodym_LowerBound_exists_bounded_rep

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hg : ∀ i, (g i).Monic)
    (hdeg : ∀ i, (g i).natDegree = q) (hq : 1 ≤ q) (r : ℕ) :
    (restrictTotalDegree (Fin d) K (q * (r - 1) + d * (q - 1))).map
      (Ideal.Quotient.mkₐ K (gridIdeal g ^ r)).toLinearMap = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨f', hf', hmem⟩ := exists_bounded_rep hg hdeg hq r f
  refine ⟨f', hf', ?_⟩
  rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, ← neg_sub]
  exact Submodule.neg_mem _ hmem
end Nikodym.LowerBound
