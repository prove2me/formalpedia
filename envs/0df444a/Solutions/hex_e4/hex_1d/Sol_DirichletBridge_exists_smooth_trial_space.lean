-- Prove2me | solution 1 for DirichletBridge.exists_smooth_trial_space
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:00.104723+00:00
-- url     : https://prove2.me/submissions/0148346c-dc2f-4667-877d-9a9851777226

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (j : ℕ) :
    ∃ W : Submodule ℝ (ℂ → ℝ), W ≤ testFunctions Ω ∧ Module.finrank ℝ W = j := by
  by_contra h
  have htop : dirichletEigenvalue Ω j = ⊤ := by
    apply top_unique
    unfold dirichletEigenvalue
    refine le_iInf fun W => le_iInf fun hW => le_iInf fun hdim => ?_
    exact False.elim (h ⟨W, hW, hdim⟩)
  exact (dirichletEigenvalue_lt_top hopen hne j).ne htop
end DirichletBridge
