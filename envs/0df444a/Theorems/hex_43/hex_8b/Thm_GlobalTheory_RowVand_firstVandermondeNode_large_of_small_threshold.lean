-- Prove2me | Theorems.hex_43.hex_8b.Thm_GlobalTheory_RowVand_firstVandermondeNode_large_of_small_threshold
-- name    : GlobalTheory.RowVand.firstVandermondeNode_large_of_small_threshold
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:22.263062+00:00
-- url     : https://prove2.me/theorems/438bbc20-ac93-52fb-8e09-540a84185e02
-- title:
--   Row Vand: first Vandermonde Node large of small threshold
-- statement:
--   The Row Vand construction uses the first Vandermonde Node large of small threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L48-L52

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset

theorem GlobalTheory.RowVand.firstVandermondeNode_large_of_small_threshold (c : Sz.Cfg) (hc : c.Ok) (hs : c.vth ≤ 1 / 10) : 40 * c.m * c.k * c.Del ≤ c.b 1 := by sorry
