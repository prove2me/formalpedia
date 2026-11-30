-- Prove2me | solution 1 for PI.IsoDerivBFintype.polD_eq_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T09:43:31.664104+00:00
-- url     : https://prove2.me/submissions/ca4bc673-cdb7-47df-9a00-3d7459376cc1

import Mathlib
import Definitions.hex_79.hex_ac.Def_Formalism_PeriodIntegrals_IsoDerivB
import Definitions.hex_51.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ExistsOePerm
import Definitions.hex_fd.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ApplyAt0EqSum
import Definitions.hex_d1.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_IsoDerivB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.IsoDerivBFintype
open PI.IsoDerivB
variable {T : Type} {N N' : ℕ} (s : T → ℂ) (y' : T → Matrix (Fin N') (Fin N') ℂ)
namespace PI.IsoDerivBFintype
theorem _root_.solution (Q : MvPolynomial (FrV T N) ℂ) :
    polD s Q y' = MvPolynomial.aeval (gD s y') Q := rfl
end PI.IsoDerivBFintype
