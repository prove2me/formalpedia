-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.integrality_at_forms_of_increments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:31:34.755155+00:00
-- url     : https://prove2.me/submissions/1fb7f922-28bb-4879-9179-7c2e9e618880

import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Theorems.hex_88.hex_b2.Thm_PI_UnitaryGroupMassFormula_IAT_upValInt0_of
import Theorems.hex_72.hex_d3.Thm_PI_UnitaryGroupMassFormula_IAT_dnValInt0_of
import Theorems.hex_dd.hex_94.Thm_PI_UnitaryGroupMassFormula_IAT_integrality_at_forms_of_values


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution
    (hR : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → HeckeRationalLevelZero D u)
    (hU : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → UpIncInt0 T)
    (hD : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → DnIncInt0 T)
    (D : D7) (u : D.what₂.Word) : Formalism.MainNotions.RT.IntegralityLevelZeroUnderForms D u := integrality_at_forms_of_values hR (fun D u T hC hA hS => upValInt0_of T (hU D u T hC hA hS))
    (fun D u T hC hA hS => dnValInt0_of T (hD D u T hC hA hS)) D u
end PI.UnitaryGroupMassFormula.IAT
