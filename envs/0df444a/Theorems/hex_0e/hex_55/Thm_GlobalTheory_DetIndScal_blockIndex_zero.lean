-- Prove2me | Theorems.hex_0e.hex_55.Thm_GlobalTheory_DetIndScal_blockIndex_zero
-- name    : GlobalTheory.DetIndScal.blockIndex_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:59.908754+00:00
-- url     : https://prove2.me/theorems/0e550969-275d-528f-a0e0-d43da2a20096
-- title:
--   Det Ind Scal: block Index zero
-- statement:
--   The Det Ind Scal construction uses the block Index zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L23-L25

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_0d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReductionStatement
import Definitions.hex_b8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducibleStatement
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreMemInducedSpaceStatement
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhatStatement
import Definitions.hex_33.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankFibreStatement
import Definitions.hex_b4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreZeroMemCoinvariantsStatement
import Definitions.hex_00.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCharacterTranslatesCoinvariant
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.DetIndScal
open Matrix GlobalTheory.RankFibre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DetIndScal.blockIndex_zero (a a' : ℕ) (i : Fin a) : e2 a a' ⟨0, i⟩ = blocks a a' ⟨false, i⟩ := by sorry
