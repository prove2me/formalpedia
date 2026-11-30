-- Prove2me | Theorems.hex_3a.hex_ba.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mem_Qsp
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.mem_Qsp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:11.210552+00:00
-- url     : https://prove2.me/theorems/3abab3cc-ea47-4b70-a53b-503ef8dc28c8
-- title:
--   Normal Vector Pairings: mem Qsp
-- statement:
--   The Normal Vector Pairings construction uses the mem Qsp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GflagSwap.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GflagSwap.lean#L48-L63

import Mathlib
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.mem_Qsp (F : FlagG S r T) (H : Submodule E S.V) {v : S.V} :
    v ∈ Qsp F H ↔ (∀ x ∈ F.X, S.hT x v = 0) ∧ S.hT F.z v = 0 ∧ ∀ h ∈ H, S.hT h v = 0 := by sorry
