-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.star_dA
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:44:11.950134+00:00
-- url     : https://prove2.me/submissions/ce5b3f36-3401-4460-b423-8050be9ee954

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_ab.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx6_star_G
import Theorems.hex_cd.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_G
import Theorems.hex_82.hex_5f.Thm_Formalism_FourierDecayAlt_P_Mx6_star_xC
import Theorems.hex_db.hex_6f.Thm_Formalism_FourierDecayAlt_P_Mx6_star_qC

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
theorem _root_.solution (u : ℂ) : star (dA P (star u)) = dA P u := by
  rw [dA, dA, star_smul, star_qC, star_mul, star_G, star_kap, kap_G]
  congr 3
  funext π
  have : star u + 1 = star (u + 1) := by simp
  rw [star_inv₀, this, star_xC]
end Formalism.FourierDecayAlt.P.Mx6
