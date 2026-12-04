-- Prove2me | Theorems.hex_43.hex_55.Thm_Formalism_L2_SG_Pf_OrderedProducts_ptWeightFrom_eq
-- name    : Formalism.L2.SG.Pf.OrderedProducts.ptWeightFrom_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:04:23.610097+00:00
-- url     : https://prove2.me/theorems/4355cedd-1484-565f-8486-a8a55bd04e20
-- title:
--   Ordered Products: pt Weight From eq
-- statement:
--   The Ordered Products construction uses the pt Weight From eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L57-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L57-L89

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (k r : ℕ) (T T' : ℝ)

theorem Formalism.L2.SG.Pf.OrderedProducts.ptWeightFrom_eq (hk : 1 ≤ k) : ∀ (L : List (ℂ × ℕ)) (a : ℕ), (∀ b ∈ L, 1 ≤ b.2) →
    a + (L.map Prod.snd).sum = r + 1 → ptWeightFrom k r T T' a L = gW T T' L ^ (k - 1) * oprod (eG r) a L
  := by sorry
