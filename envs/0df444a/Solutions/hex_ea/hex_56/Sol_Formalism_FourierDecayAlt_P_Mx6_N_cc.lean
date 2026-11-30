-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.N_cc
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:58:16.937806+00:00
-- url     : https://prove2.me/submissions/60407596-0844-44f8-85ac-df50b23c49d4

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_83.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_abs_Nc
import Theorems.hex_e3.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_zb
import Theorems.hex_e0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_G
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm
import Theorems.hex_6e.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx6_N_zb
import Theorems.hex_70.hex_2e.Thm_Formalism_FourierDecayAlt_P_Mx6_nabla_star_gamma_relations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6
theorem _root_.solution : nabA P * cc P = cc P * nabA P - cc P * cc P :=
  abs_Nc _ _ _ (N_zb P) (nabla_star_gamma_relations P) (fcomm P (mem_G P) (mem_zb P))
end Formalism.FourierDecayAlt.P.Mx6
