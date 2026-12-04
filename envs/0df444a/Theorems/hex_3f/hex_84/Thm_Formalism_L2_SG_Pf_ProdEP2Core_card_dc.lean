-- Prove2me | Theorems.hex_3f.hex_84.Thm_Formalism_L2_SG_Pf_ProdEP2Core_card_dc
-- name    : Formalism.L2.SG.Pf.ProdEP2Core.card_dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:46.771587+00:00
-- url     : https://prove2.me/theorems/3f84c0f7-2542-5c0a-866a-f2c16f620b67
-- title:
--   Prod EP2 Core: card dc
-- statement:
--   The Prod EP2 Core construction uses the card dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L85-L87

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {K : Type} [Group K] (A : Subgroup K) (π : K →* A) (H : Subgroup K)

theorem Formalism.L2.SG.Pf.ProdEP2Core.card_dc (hπ : ∀ a : A, π a = a) :
    Nat.card (Quotient (Setoid.ker (dcMap A π H))) = (H.map π).index := by sorry
