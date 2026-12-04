-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.omDerFar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:43:36.556505+00:00
-- url     : https://prove2.me/submissions/148e2e88-d84f-412d-a297-1cac66a9b7fa

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_43.hex_76.Thm_Formalism_IndefR_Fock_Der_actO_far
import Theorems.hex_fd.hex_c4.Thm_Formalism_IndefR_Fock_Der_oneP_atOnly
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.DRho
open scoped TensorProduct
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (D : D7) : OmDerFar D := by
  intro hLine ψ θ S T χS χT om hθ hW τ XS XT hXS hXT w hw F hF
  obtain rfl := Eqv.eq_thetaC D hθ
  funext x
  have key : (fun t : ℝ => om (oneP (Eqv.thetaC D) S τ XS t, oneP (Eqv.thetaC D) T τ XT t) (heisO ψ S T w F) x) =
      fun t => ψ (symplOH S T x w) * om (oneP (Eqv.thetaC D) S τ XS t, oneP (Eqv.thetaC D) T τ XT t) F (x + w) := by
    funext t
    rw [hW.om_heis _ _ w F hF, actO_far (oneP_atOnly S τ XS t) (oneP_atOnly T τ XT t) w hw]
    rfl
  show deriv (fun t : ℝ => om (oneP (Eqv.thetaC D) S τ XS t, oneP (Eqv.thetaC D) T τ XT t) (heisO ψ S T w F) x) 0 =
    ψ (symplOH S T x w) * deriv (fun t : ℝ => om (oneP (Eqv.thetaC D) S τ XS t, oneP (Eqv.thetaC D) T τ XT t) F (x + w)) 0
  rw [key, deriv_const_mul_field]
end Formalism.IndefR.Fock.Der
