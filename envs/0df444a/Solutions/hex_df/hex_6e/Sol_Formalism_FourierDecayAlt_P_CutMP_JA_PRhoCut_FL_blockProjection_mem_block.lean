-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.blockProjection_mem_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:44.704558+00:00
-- url     : https://prove2.me/submissions/d7291a08-f5e1-4ed5-a970-65bf81a144bd

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
theorem _root_.solution (x : Fin (2 * r + k + 1) → ℂ) : inWb k r (SSn.wbP k r x) := by
  intro i hi; unfold SSn.wbP; rw [if_neg (by omega)]
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
