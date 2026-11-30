-- Prove2me | solution 1 for LateralTheory.E.LeafIntClosureAlgPf.isIntegrallyClosed_intClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:16.070193+00:00
-- url     : https://prove2.me/submissions/0015b366-e92f-4623-a249-40eeb988a6a8

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
import Theorems.hex_4b.hex_e4.Thm_LateralTheory_E_LeafIntClosureAlgPf_isFractionRing_intClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
variable (Ω)
namespace LateralTheory.E.LeafIntClosureAlgPf
theorem _root_.solution (u : L) [FiniteDimensional (IntermediateField.adjoin Ω {u}) L] :
    IsIntegrallyClosed (integralClosure (Algebra.adjoin Ω {u}) L) := by
  have := isFractionRing_intClosure Ω u
  rw [isIntegrallyClosed_iff L]
  intro x hx
  exact ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩
end LateralTheory.E.LeafIntClosureAlgPf
