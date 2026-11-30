-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.mem_weightSpace_iff_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:25.871224+00:00
-- url     : https://prove2.me/submissions/dcd4eadd-633b-4448-a205-33aab41e74d6

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (S : HidaSetting k V P R) (κ : P ⊕ R → ℤ) (v : V) :
    v ∈ S.wt κ ↔ ∀ a, S.E a a v = (κ a : k) • v := by
  simp [HidaSetting.wt, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
end Formalism.CohomologicalDescent.Symmetrization
