-- Prove2me | Theorems.hex_39.hex_63.Thm_Formalism_L2_SG_Pf_AlTieLG_newton_quad
-- name    : Formalism.L2.SG.Pf.AlTieLG.newton_quad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:56:05.564153+00:00
-- url     : https://prove2.me/theorems/39635b89-2ccd-51df-9210-4a7ab5d770af
-- title:
--   Al Tie LG: newton quad
-- statement:
--   The Al Tie LG construction uses the newton quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L14-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L14-L68

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology

theorem Formalism.L2.SG.Pf.AlTieLG.newton_quad {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (tr nm c : K) (hc : tr ^ 2 - 4 * nm = c) (hc1 : ‖c‖ = 1) (h4 : ‖(4 : K)‖ ≤ 1)
    (a₀ : K) (h0 : ‖a₀ ^ 2 - tr * a₀ + nm‖ < 1) : ∃ α : K, α ^ 2 - tr * α + nm = 0 := by sorry
