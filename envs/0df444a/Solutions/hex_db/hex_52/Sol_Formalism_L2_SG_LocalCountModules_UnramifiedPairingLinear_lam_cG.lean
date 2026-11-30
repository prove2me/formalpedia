-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.lam_cG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:01:32.705507+00:00
-- url     : https://prove2.me/submissions/96c671c6-e6cd-475f-8847-a5b6ecf13a97

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_b1.hex_89.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b
import Theorems.hex_7b.hex_7f.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_inl_eq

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
include hu hG
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (Y : Ix r → O) :
    lamC (Z.map O.subtype) (fun j => (Y (Sum.inl j) : E)) =
      cG O cj Z T T' Y (Sum.inr (Fin.last r)) -
        (Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) * (T * cG O cj Z T T' Y (Sum.inl (Fin.last r))) := by
  rw [lamC, inl_eq O cj Z T T' hG Y, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec, Pi.sub_apply, mulVec_single_apply']
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
