-- Prove2me | Theorems.hex_05.hex_da.Thm_Formalism_L2_Col_clPf_sum_blk
-- name    : Formalism.L2.Col.clPf_sum_blk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:07.382738+00:00
-- url     : https://prove2.me/theorems/05dade52-5188-5a0b-86f4-d219f66d2b73
-- title:
--   Col: cl Pf sum blk
-- statement:
--   The Col construction uses the cl Pf sum blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L277-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L277-L280

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_sum_blk {M : Type} [AddCommMonoid M] (b t : ℕ) (f : ℕ → M) :
    ∑ v : Fin t, f (b + v.1) = ∑ u ∈ Finset.Ico b (b + t), f u := by sorry
