-- Prove2me | solution 1 for DirichletBridge.energyForm_eq_domainGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:19.712742+00:00
-- url     : https://prove2.me/submissions/c8b328e0-f5b4-4155-a670-5331f556e8ae

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_cb.hex_be.Thm_DirichletBridge_inner_restrictL2_eq_of_compl_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u v : H01 Ω) :
    energyForm Ω u v = ⟪domainGradient Ω 0 u, domainGradient Ω 0 v⟫_ℝ +
      ⟪domainGradient Ω 1 u, domainGradient Ω 1 v⟫_ℝ := by
  unfold domainGradient
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_restrictL2_eq_of_compl_zero Ω hΩ (gradient Ω 0 u) (gradient Ω 0 v)
      (restrictL2_compl_gradient_zero Ω hΩ 0 u) (restrictL2_compl_gradient_zero Ω hΩ 0 v),
    inner_restrictL2_eq_of_compl_zero Ω hΩ (gradient Ω 1 u) (gradient Ω 1 v)
      (restrictL2_compl_gradient_zero Ω hΩ 1 u) (restrictL2_compl_gradient_zero Ω hΩ 1 v)]
  rfl
end DirichletBridge
