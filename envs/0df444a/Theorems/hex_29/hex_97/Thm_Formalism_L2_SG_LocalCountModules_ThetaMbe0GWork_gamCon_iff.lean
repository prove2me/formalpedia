-- Prove2me | Theorems.hex_29.hex_97.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gamCon_iff
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.gamCon_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:54.434445+00:00
-- url     : https://prove2.me/theorems/2997a108-1ea0-47bb-90a1-b75fe8b36f0b
-- title:
--   Theta Mbe0 GWork: gam Con iff
-- statement:
--   The Theta Mbe0 GWork construction uses the gam Con iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L66-L85

import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
import Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}
variable (q : E)

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.gamCon_iff (h : ScHyp O cj qi T T' α) (hqO : q ∈ O) (Y Y' Y'' : Ix r → O) :
    ((∀ a : Fin r, Y (Sum.inl a.castSucc) = 0) ∧
      (∀ a : Fin r, (Y' (Sum.inl a.castSucc) : E) + q * Y' (Sum.inr a.castSucc) = 0) ∧
      (∀ i, (Y i : E) - Y' i = q * Y'' i)) ↔
    ((∀ a : Fin r, scPhi h Y (Sum.inl a.castSucc) = 0) ∧
      (∀ a : Fin r, ((scPhi h Y' (Sum.inl a.castSucc) : O) : E) + q * (scPhi h Y' (Sum.inr a.castSucc) : O) = 0) ∧
      (∀ i, ((scPhi h Y i : O) : E) - (scPhi h Y' i : O) = q * (scPhi h Y'' i : O))) := by sorry
