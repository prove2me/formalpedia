-- Prove2me | Theorems.hex_08.hex_cf.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_mk_elim
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.mk_elim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:07:03.42213+00:00
-- url     : https://prove2.me/theorems/08cf74b4-ca83-592f-9f72-23367f69a958
-- title:
--   Unramified Pairing Algebraic: mk elim
-- statement:
--   The Unramified Pairing Algebraic construction uses the mk elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L81-L87

import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.mk_elim (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) (y y' : Fin (r + 1) → O) :
    (Submodule.Quotient.mk (Sum.elim y y') : (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t') =
      iL O cj hO Z t t' (Submodule.Quotient.mk y) + iR O cj hO Z t t' (Submodule.Quotient.mk y') := by sorry
