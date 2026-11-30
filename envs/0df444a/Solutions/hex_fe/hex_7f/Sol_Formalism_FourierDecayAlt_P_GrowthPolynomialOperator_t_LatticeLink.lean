-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GrowthPolynomialOperator.t_LatticeLink
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:09:02.686801+00:00
-- url     : https://prove2.me/submissions/7fcd8daa-af17-49e4-a317-cb018076932d

import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_92.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PullLatticeTypedUnit
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_da.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationScaledIdealMemIff
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_ad.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GrowthOfBasic
import Theorems.hex_7b.hex_e6.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_t_PullLatticeOrdinary
import Theorems.hex_96.hex_da.Thm_Formalism_FourierDecayAlt_P_intersection_of_local
import Theorems.hex_4c.hex_9c.Thm_Formalism_FourierDecayAlt_P_lattice_of_local
import Theorems.hex_13.hex_db.Thm_Formalism_FourierDecayAlt_P_pull_lattice_typed
import Theorems.hex_ba.hex_71.Thm_Formalism_FourierDecayAlt_P_pull_lattice_typed_unit
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_pull_lift_typed
import Theorems.hex_51.hex_0e.Thm_Formalism_FourierDecayAlt_P_pull_lift_typed_unit
import Theorems.hex_99.hex_a6.Thm_Formalism_FourierDecayAlt_P_twistedIsRealOrderLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GrowthPolynomialOperator
open NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PB
namespace Formalism.FourierDecayAlt.P.GrowthPolynomialOperator
theorem _root_.solution : LatticeLink :=
  ⟨Formalism.FourierDecayAlt.P.intersection_of_local, Formalism.FourierDecayAlt.P.lattice_of_local,
    Formalism.FourierDecayAlt.P.twistedIsRealOrderLattice, Formalism.FourierDecayAlt.P.pull_lattice_typed,
    Formalism.FourierDecayAlt.P.pull_lattice_typed_unit, Formalism.FourierDecayAlt.P.pull_lift_typed,
    Formalism.FourierDecayAlt.P.pull_lift_typed_unit, t_PullLatticeOrdinary⟩
end Formalism.FourierDecayAlt.P.GrowthPolynomialOperator
