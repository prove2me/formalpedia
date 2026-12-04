-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StandardPairingDecay.pStdC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:22.981621+00:00
-- url     : https://prove2.me/submissions/3c3b5e05-a1ec-4df0-b67e-799da1f7928c

import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Theorems.hex_bd.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBO_pStdCpt_of_heads


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
theorem _root_.solution (hP : P5.ThmPActualCpt) (hRH : KB.RadHead) (hHT : KB.HeadTop) : PStdC :=
  Formalism.FourierDecayAlt.P.PBO.pStdCpt_of_heads hP hRH hHT
end Formalism.FourierDecayAlt.P.StandardPairingDecay
