-- Prove2me | solution 1 for Nikodym.LowerBound.sum_smul_map_coeffProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:05.529008+00:00
-- url     : https://prove2.me/submissions/97e00eab-f23f-446a-bbb3-1724df2de5a3

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.coeff_coeffProj

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution {β : Type*} (b : Module.Basis β K K')
    (g' : MvPolynomial (Fin d) K') {s : Finset β}
    (hs : ∀ α ∈ g'.support, (b.repr (g'.coeff α)).support ⊆ s) :
    ∑ j ∈ s, b j • ι (coeffProj (b.coord j) g') = g' := by
  ext α
  rw [coeff_sum]
  simp only [coeff_smul, coeff_map, coeff_coeffProj, Module.Basis.coord_apply]
  have hsub : (b.repr (g'.coeff α)).support ⊆ s := by
    by_cases hα : α ∈ g'.support
    · exact hs α hα
    · rw [notMem_support_iff.mp hα, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_rhs => rw [← b.linearCombination_repr (g'.coeff α), Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hsub _ (fun j _ ↦ zero_smul K (b j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, Algebra.smul_def, mul_comm]
end Nikodym.LowerBound
