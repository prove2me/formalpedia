-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.cutSH_opClosed_of_famJFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:12:13.4776+00:00
-- url     : https://prove2.me/submissions/b50e2be1-6e89-48f9-9373-b9881f5ecf8d

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d3.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamAlg
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_9b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHRepLin
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Definitions.hex_e5.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHOpClosed
import Theorems.hex_43.hex_28.Thm_Formalism_FourierDecayAlt_P_CutSH_cutSH_opClosed_of
import Theorems.hex_de.hex_01.Thm_Formalism_FourierDecayAlt_P_cutSH_opClosed_of
import Theorems.hex_14.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutSH_cell_compatibility
import Theorems.hex_a6.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutSH_family_algebraic
import Theorems.hex_f3.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutSH_representation_linear
import Theorems.hex_74.hex_f1.Thm_Formalism_FourierDecayAlt_P_family_derivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (h5 : Formalism.FourierDecayAlt.P.CutSH.FamJFDeriv) : Formalism.FourierDecayAlt.P.CutSH.OpClosed :=
  Formalism.FourierDecayAlt.P.CutSH.cutSH_opClosed_of Formalism.FourierDecayAlt.P.CutSH.family_algebraic Formalism.FourierDecayAlt.P.family_derivative
    Formalism.FourierDecayAlt.P.CutSH.representation_linear h5 Formalism.FourierDecayAlt.P.CutSH.cell_compatibility
end Formalism.FourierDecayAlt.P
