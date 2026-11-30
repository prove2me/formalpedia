-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.vecMul_cG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:12.785272+00:00
-- url     : https://prove2.me/submissions/e354ab36-95ca-453c-8db0-bd3752be353a

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
  (hu : IsUnit (Z.map O.subtype).det) (T T' : E)
  (hG : IsUnit (gramC cj (Z.map O.subtype) T T').det)
include hG
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (Y : Ix r → O) :
    Matrix.vecMul (cG O cj Z T T' Y) (gramC cj (Z.map O.subtype) T T') = fun j => (Y j : E) := by
  unfold cG
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
