-- Prove2me | solution 1 for PI.NRL.normRepStep_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:47:59.168153+00:00
-- url     : https://prove2.me/submissions/e71b1fd3-4ddf-4b0b-82d6-83f051a3bd4d

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_b2.hex_a6.Def_Formalism_PeriodIntegrals_NormRepLift
import Definitions.hex_b8.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_IntLatOfUnimod
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Theorems.hex_51.hex_b6.Thm_PI_NRL_rowVec_of
import Theorems.hex_2f.hex_35.Thm_PI_NRL_normRepStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (hS : TermStable D u u')
    (hP : PrimeHyp D u (Tu D u')) (htr : Odd (gS D) ∨ TraceOne D) : PI.NormRepLift.NormRepStep D u u' :=
  normRepStep_of D u u' hS hP (rowVec_of D u (Tu D u') htr)
end PI.NRL
