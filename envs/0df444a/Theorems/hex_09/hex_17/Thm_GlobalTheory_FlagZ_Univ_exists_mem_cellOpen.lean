-- Prove2me | Theorems.hex_09.hex_17.Thm_GlobalTheory_FlagZ_Univ_exists_mem_cellOpen
-- name    : GlobalTheory.FlagZ.Univ.exists_mem_cellOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:52:31.433587+00:00
-- url     : https://prove2.me/theorems/0917e1bf-e964-53e3-8a68-d8311dce829f
-- title:
--   Univ: exists mem cell Open
-- statement:
--   The Univ construction uses the exists mem cell Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalSubbundleRank.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalSubbundleRank.lean#L25-L28

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStalkColumnSpanStatement
import Definitions.hex_c7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalkStatement
import Definitions.hex_67.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagStalkSpanStatement
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrameStatement
import Definitions.hex_19.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameMembershipStatement
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExistsStatement
import Definitions.hex_43.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExistsStatement
import Definitions.hex_fc.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ

theorem GlobalTheory.FlagZ.Univ.exists_mem_cellOpen (ι : Type) [Fintype ι] (N : ℕ) (y : Fl ι N) :
    ∃ w : ι → Equiv.Perm (Fin N), y ∈ cellOpen ι N w := by sorry
