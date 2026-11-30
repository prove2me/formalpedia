-- Prove2me | solution 1 for Complex.isOpen_mvBetaConvergent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:06.228639+00:00
-- url     : https://prove2.me/submissions/875df1ee-dc08-41a6-bef1-69be90a01f7e

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic

set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution : IsOpen (mvBetaConvergent : Set (ι → ℂ)) := by
  rw [show (mvBetaConvergent : Set (ι → ℂ)) =
      ⋂ i, {b : ι → ℂ | 0 < (b i).re} by
    ext b
    simp [mvBetaConvergent]]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_apply i))
end Complex
