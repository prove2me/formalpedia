-- Prove2me | Theorems.hex_3b.hex_2d.Thm_Formalism_L2_SG_Pf_OrderedProducts_comp_len_pos
-- name    : Formalism.L2.SG.Pf.OrderedProducts.comp_len_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:36:26.988913+00:00
-- url     : https://prove2.me/theorems/3b2d1aad-0150-5389-8421-b8fa8dee08e5
-- title:
--   Ordered Products: comp len pos
-- statement:
--   The Ordered Products construction uses the comp len pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L113-L116

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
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

theorem Formalism.L2.SG.Pf.OrderedProducts.comp_len_pos {n : ℕ} (c : Composition (n + 1)) : 0 < c.length := by sorry
