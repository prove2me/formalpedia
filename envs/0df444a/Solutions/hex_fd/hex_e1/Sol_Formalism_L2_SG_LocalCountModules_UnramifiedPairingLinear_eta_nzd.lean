-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.eta_nzd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:35.529441+00:00
-- url     : https://prove2.me/submissions/9665eb65-d86d-430d-83a8-da356c748a6d

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_ac.hex_6d.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_uniq_core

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
include hcj hu hG
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (u : E)
    (h : (1 - T * T' * ((Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) *
      cj ((Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r)))) * u = 0) : u = 0 := by
  set κ := (Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r)
  refine (uniq_core O cj hcj Z hu T T' hG (κ * (T * u)) u rfl ?_).2
  linear_combination h
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
