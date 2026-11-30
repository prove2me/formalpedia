-- Prove2me | Theorems.hex_33.hex_fc.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_inr_eq
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.inr_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:27:35.36613+00:00
-- url     : https://prove2.me/theorems/33fc3b0e-ea8f-58d2-8a2d-139e8107e8b4
-- title:
--   Unramified Pairing Linear: inr eq
-- statement:
--   The Unramified Pairing Linear construction uses the inr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L67-L75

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

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.inr_eq (Y : Ix r → O) :
    (fun j => (Y (Sum.inr j) : E)) =
      (fun b => ∑ a, cj ((Z.map O.subtype) a b) * cG O cj Z T T' Y (Sum.inl a)) -
      Pi.single (Fin.last r) (T' * cG O cj Z T T' Y (Sum.inr (Fin.last r))) := by sorry
