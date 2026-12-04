-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.JBf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:46:07.422149+00:00
-- url     : https://prove2.me/submissions/f435a2ba-4e2e-47c3-8734-770873bd1fe6

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Theorems.hex_ec.hex_34.Thm_Formalism_L2_SG_Pf_SlabNDensePf_map_cT
import Theorems.hex_7d.hex_af.Thm_Formalism_L2_SG_Pf_UnipB_JB_eq
import Theorems.hex_8d.hex_71.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_map_cT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
attribute [local instance] starRA
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : JBf X = (Bf X)ᴴ * JA X * Bf X := by
  unfold JBf Bf
  rw [JB_eq, Matrix.map_mul, Matrix.map_mul, map_cT]
end Formalism.L2.SG.Pf.SlabNDensePf
