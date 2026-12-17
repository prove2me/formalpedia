-- Prove2me | Theorems.hex_43.hex_05.Thm_P2M_GlobalTheory_T_exists_pow_mul_mem_codimOne_regular_chart__efe241bfbc0f
-- name    : P2M_GlobalTheory_T_exists_pow_mul_mem_codimOne_regular_chart__efe241bfbc0f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:23:17.510877+00:00
-- url     : https://prove2.me/theorems/43057816-5c09-5f9b-887d-4f2fa0981fa5
-- title:
--   P2 M Global Theory T exists pow mul mem codim One regular chart  efe241bfbc0f: P2 M Global Theory T exists pow mul mem codim One regular chart  efe241bfbc0f
-- statement:
--   The P2 M Global Theory T exists pow mul mem codim One regular chart  efe241bfbc0f construction uses the P2 M Global Theory T exists pow mul mem codim One regular chart  efe241bfbc0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulMemCodimOneRegularChartStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulMemCodimOneRegularChartStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChart
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pow_mul_mem_codimOne_regular_chart__efe241bfbc0f : ∀ (σ : Setup) (x : Sp σ.R) (u : σ.A.left.functionField), ∃ m : ℕ, σ.c₀ σ.f ^ m * u ∈ σ.W x := by sorry

alias «GlobalTheory».«T».«exists_pow_mul_mem_codimOne_regular_chart'» := P2M_GlobalTheory_T_exists_pow_mul_mem_codimOne_regular_chart__efe241bfbc0f
