-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.qOf_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:48:56.451489+00:00
-- url     : https://prove2.me/submissions/c36c4a6e-d573-4118-a33b-1e58c7078c55

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_9e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLLocal
import Theorems.hex_19.hex_3d.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_cmin_gq
import Theorems.hex_77.hex_d6.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_zeta_gq
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) {q : (Fin r → ℂ) × ℂ}
    (hq : q ∈ JF.QDom k r D.z D.z') : qOf k r D.z D.z' (B.gq D q) = q :=
  Prod.ext (funext fun a => Formalism.FourierDecayAlt.P.BigCellZetaMinors.cmin_gq D hq a) (Formalism.FourierDecayAlt.P.BigCellZetaMinors.zeta_gq D hq)
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
