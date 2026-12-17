-- Prove2me | Theorems.hex_11.hex_95.Thm_P2M_GlobalTheory_DescGraded_c__mem_W_9f116a120b9d
-- name    : P2M_GlobalTheory_DescGraded_c__mem_W_9f116a120b9d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:00.544252+00:00
-- url     : https://prove2.me/theorems/119576b1-97e5-51df-931e-c68ac47a70a8
-- title:
--   P2 M Global Theory Desc Graded c  mem W 9f116a120b9d: P2 M Global Theory Desc Graded c  mem W 9f116a120b9d
-- statement:
--   The P2 M Global Theory Desc Graded c  mem W 9f116a120b9d construction uses the P2 M Global Theory Desc Graded c  mem W 9f116a120b9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescentGradedFamilyNonzero.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescentGradedFamilyNonzero.lean#L38-L42

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_81.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentGradedFamilyNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.DescGraded

theorem P2M_GlobalTheory_DescGraded_c__mem_W_9f116a120b9d (σ : Setup) (x : Sp σ.R) (r : σ.R) : σ.c₀ r ∈ σ.W x := by sorry

alias «GlobalTheory».«DescGraded».«c₀_mem_W» := P2M_GlobalTheory_DescGraded_c__mem_W_9f116a120b9d
