-- Prove2me | Theorems.hex_20.hex_8f.Thm_Formalism_L2_Col_ranks_frame_inequalities
-- name    : Formalism.L2.Col.ranks_frame_inequalities
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:40.291328+00:00
-- url     : https://prove2.me/theorems/208f81ad-f5dc-5097-b9e9-c2dd68c0c889
-- title:
--   Col: ranks frame inequalities
-- statement:
--   The Col construction uses the ranks frame inequalities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L719-L730
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L719-L730

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.ranks_frame_inequalities (R : Ranks) {m2 j : ℕ} (hm : R.m = m2 + 2) (hj : j ≤ m2 + 1) :
    R.k ≤ R.N j ∧ R.k + R.rS < R.r ∧ R.r + j * R.t = R.N j + cOf R j ∧ 0 < R.t := by sorry
