-- Prove2me | Theorems.hex_08.hex_4a.Thm_Formalism_IrreducibleCountingLemmas_Z_inertFactor_sub_one_le
-- name    : Formalism.IrreducibleCountingLemmas.Z.inertFactor_sub_one_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:09:13.251396+00:00
-- url     : https://prove2.me/theorems/084af564-ce83-4f43-9863-0be26201a91a
-- title:
--   Z: inert Factor sub one le
-- statement:
--   The Z construction uses the inert Factor sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/CardLtAddCardGtAddCardEq.lean#L269-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/CardLtAddCardGtAddCardEq.lean#L269-L288

import Definitions.hex_30.hex_f6.Def_Formalism_PadicSubsetSums_CentralIdempotents_FactorOverLocalSubalgebraMonic
import Definitions.hex_e0.hex_65.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZReuse
import Definitions.hex_da.hex_0b.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZCircleCharExtends
import Definitions.hex_d2.hex_04.Def_Formalism_PadicSubsetSums_StableGradedCounts_FactorOverLocalSubalgebra
import Definitions.hex_3a.hex_b8.Def_Formalism_PadicSubsetSums_StableGradedCounts_CharpolyFactorAnnihilator
import Definitions.hex_0d.hex_95.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZGoodCuspidal
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z

theorem Formalism.IrreducibleCountingLemmas.Z.inertFactor_sub_one_le (q : ℝ) (ch s : ℂ) (hq : 2 ≤ q) (hch : ‖ch‖ = 1)
    (hs : 1 / 2 < s.re) : ‖inertFactor q ch s - 1‖ ≤ 4 * q ^ (-2 * s.re) := by sorry
