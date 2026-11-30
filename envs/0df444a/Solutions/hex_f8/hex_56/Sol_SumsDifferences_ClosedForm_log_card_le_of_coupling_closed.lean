-- Prove2me | solution 1 for SumsDifferences.ClosedForm.log_card_le_of_coupling_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:51:14.814003+00:00
-- url     : https://prove2.me/submissions/1f5aaaf5-2a0f-4869-9400-630f752ca46d

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_5c.hex_1a.Thm_SumsDifferences_CoupledForms_two_copy_ineq_sym
public import Theorems.hex_dc.hex_a5.Thm_SumsDifferences_ClosedForm_ent_nonneg_of_isLaw
public import Theorems.hex_2a.hex_6a.Thm_SumsDifferences_CoupledEntropy_ent_mul_le_log_card
public import Theorems.hex_db.hex_51.Thm_SumsDifferences_CoupledEntropy_grid_concave
public import Theorems.hex_78.hex_22.Thm_SumsDifferences_CoupledEntropy_isLaw_P
public import Theorems.hex_41.hex_eb.Thm_SumsDifferences_CoupledEntropy_isLaw_margFst
public import Theorems.hex_2b.hex_a4.Thm_SumsDifferences_CoupledEntropy_isLaw_margSnd
public import Theorems.hex_15.hex_32.Thm_SumsDifferences_CoupledEntropy_link
public import Theorems.hex_5d.hex_32.Thm_SumsDifferences_CoupledEntropy_support_margFst_subset
public import Theorems.hex_79.hex_d3.Thm_SumsDifferences_CoupledEntropy_support_margSnd_subset
public import Theorems.hex_87.hex_e6.Thm_SumsDifferences_GridClosedForm_grid_closed_form


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.ClosedForm
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') {X Y : Finset G}
    (hXY : Γ ⊆ X ×ˢ Y) :
    (21512 * exp 1 + 3148) * Real.log #Γ ≤ (37804 * exp 1 - 13144) * Real.log #(X + Y) := by
  have hμ : IsLaw (margFst Γ) := isLaw_margFst hΓ
  have hν : IsLaw (margSnd Γ) := isLaw_margSnd hΓ
  refine GridClosedForm.grid_closed_form (fun i j => ent (P (margFst Γ) (margSnd Γ) i j)) _ _
    (fun i j => (grid_concave hμ hν i j).1) (fun i j => (grid_concave hμ hν i j).2.1)
    (fun i j => (grid_concave hμ hν i j).2.2.1) (fun i j => (grid_concave hμ hν i j).2.2.2)
    (fun i j => ent_nonneg_of_isLaw (isLaw_P hμ hν i j)) (fun i j => link hΓ hinj i j)
    ?_ (two_copy_ineq_sym hΓ hinj hXY)
  have := ent_mul_le_log_card hμ hν (support_margFst_subset hXY) (support_margSnd_subset hXY)
  simpa [P] using this
end SumsDifferences.ClosedForm
