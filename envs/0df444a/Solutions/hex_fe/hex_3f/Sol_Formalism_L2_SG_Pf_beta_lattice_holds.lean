-- Prove2me | solution 1 for Formalism.L2.SG.Pf.beta_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:13:31.592147+00:00
-- url     : https://prove2.me/submissions/40a65895-4a02-438e-8831-c9895fc7cd5f

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_f6.hex_d2.Thm_Formalism_L2_SG_Pf_betaL_of
import Theorems.hex_eb.hex_c6.Thm_Formalism_L2_SG_Pf_posW_holds
import Theorems.hex_9b.hex_01.Thm_Formalism_L2_SG_Pf_iotaLift_holds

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Corank
namespace Formalism.L2.SG.Pf
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word), BetaL D u u' :=
  fun D u u' => betaL_of D u u' (iotaLift_holds D u u') (posW_holds D)
end Formalism.L2.SG.Pf
