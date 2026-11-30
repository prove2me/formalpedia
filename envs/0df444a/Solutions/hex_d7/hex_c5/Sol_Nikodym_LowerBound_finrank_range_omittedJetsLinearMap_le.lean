-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_range_omittedJetsLinearMap_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:51:37.060544+00:00
-- url     : https://prove2.me/submissions/2193d034-9af1-4409-928c-aea2581b69a1

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Theorems.hex_54.hex_10.Thm_Nikodym_LowerBound_finrank_pi_jetSpace_compl

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
namespace Nikodym.LowerBound
theorem _root_.solution :
    Module.finrank K (LinearMap.range (omittedJetsLinearMap I r B₀ T)) ≤
      ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r := by
  rw [← finrank_pi_jetSpace_compl]
  exact Submodule.finrank_le _
end Nikodym.LowerBound
