-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.cM_measEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:26:15.613096+00:00
-- url     : https://prove2.me/submissions/a6d006e1-2a7f-48c0-8ace-30385fdf1109

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_8e.hex_78.Thm_Formalism_L2_SG_Pf_WFL_cM_closedEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
variable {ε : Fin (2 * r + k + 1) → Bool}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution {A B A' B' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hA : A' * A = 1) (hB : B * B' = 1) : MeasurableEmbedding (cM (ε := ε) A B) :=
  (cM_closedEmb hA hB).measurableEmbedding
end Formalism.L2.SG.Pf.WFL
