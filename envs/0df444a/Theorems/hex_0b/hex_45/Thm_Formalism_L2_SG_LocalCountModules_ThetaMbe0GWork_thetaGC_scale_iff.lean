-- Prove2me | Theorems.hex_0b.hex_45.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thetaGC_scale_iff
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaGC_scale_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:43.680905+00:00
-- url     : https://prove2.me/theorems/0b4557d4-3fdd-53ef-9f05-4faf93c7061b
-- title:
--   Theta Mbe0 GWork: theta GC scale iff
-- statement:
--   The Theta Mbe0 GWork construction uses the theta GC scale iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/CardThetaGCScale.lean#L63-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/CardThetaGCScale.lean#L63-L101

import Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
import Definitions.hex_9e.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_CardThetaGCScale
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
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E} (q : E)

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaGC_scale_iff (h : ScHyp O cj qi T T' α) (hq : q * qi = 1) (hqO : q ∈ O)
    (Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (θ : DDg O cj qi Zh₁ T T' ≃ₗ[O] DDg O cj qi Zh₂ T T') :
    θ ∈ ThetaGC O cj q qi Zh₁ Zh₂ T T' ↔
      scConj h Zh₁ Zh₂ θ ∈ ThetaGC O cj q qi (Zh₁ * dlast r α) (Zh₂ * dlast r α) T T' := by sorry
