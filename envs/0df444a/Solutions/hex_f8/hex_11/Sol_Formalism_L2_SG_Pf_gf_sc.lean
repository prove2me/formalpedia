-- Prove2me | solution 1 for Formalism.L2.SG.Pf.gf_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:11.736692+00:00
-- url     : https://prove2.me/submissions/7930b115-833d-4903-a8af-4a692e724407

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_63.hex_8b.Thm_Formalism_L2_SG_Pf_gf_lc
import Theorems.hex_36.hex_e4.Thm_Formalism_L2_SG_Pf_gf_sigmaCompact
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hK : KCompact I) (hC : KCountIdx I) : SecondCountableTopology I.Gf := by
  have := gf_lc I hK
  have := gf_sigmaCompact I hK hC
  have : SigmaFinite (Measure.haar : Measure I.Gf) := Measure.IsHaarMeasure.sigmaFinite _
  exact Formalism.MainNotions.LeviCoordinates.rr_secondCountable I Measure.haar
end Formalism.L2.SG.Pf
