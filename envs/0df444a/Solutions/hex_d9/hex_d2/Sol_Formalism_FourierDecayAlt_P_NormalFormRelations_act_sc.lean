-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.act_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:04:30.400222+00:00
-- url     : https://prove2.me/submissions/2568cbb1-2d13-493d-bdd8-70c59e7e79e5

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (w : (MA.DQ P).Pr) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (MA.sc P (MA.DQ P) w) f = fun ρ => w.1 (f ρ) := by
  rw [MA.sc, Matrix.scalar_apply, act_diag]
end Formalism.FourierDecayAlt.P.NormalFormRelations
