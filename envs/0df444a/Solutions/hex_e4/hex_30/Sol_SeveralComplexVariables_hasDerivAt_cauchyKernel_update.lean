-- Prove2me | solution 1 for SeveralComplexVariables.hasDerivAt_cauchyKernel_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:21.700002+00:00
-- url     : https://prove2.me/submissions/b87e7117-439b-4d41-8dfa-d4177dce0947

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_c7.hex_66.Thm_SeveralComplexVariables_cauchyKernel_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace SeveralComplexVariables
theorem _root_.solution (m : Fin d → ℕ) (w z : Fin d → ℂ)
    (i : Fin d) (v : ℂ) (hz : z i - v ≠ 0) :
    HasDerivAt (fun a => cauchyKernel m (update w i a) z)
      ((m i + 1 : ℂ) * cauchyKernel (update m i (m i + 1)) (update w i v) z) v := by
  have hprod : (∏ j ∈ Finset.univ.erase i, (z j - w j)⁻¹ ^ (update m i (m i + 1) j + 1)) =
      ∏ j ∈ Finset.univ.erase i, (z j - w j)⁻¹ ^ (m j + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [cauchyKernel_update]
  convert! ((((hasDerivAt_id v).const_sub (z i)).inv hz).pow (m i + 1)).const_mul
    (∏ j ∈ Finset.univ.erase i, (z j - w j)⁻¹ ^ (m j + 1)) using 1
  rw [hprod]
  simp [pow_succ, div_eq_mul_inv]
  ring
end SeveralComplexVariables
