-- Prove2me | Theorems.hex_39.hex_7b.Thm_Formalism_L2_Col_blockTriangular_mulVec_mem_partialFlag
-- name    : Formalism.L2.Col.blockTriangular_mulVec_mem_partialFlag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:46.372535+00:00
-- url     : https://prove2.me/theorems/397b5f3a-a26e-510e-b068-8f3ab4e4115d
-- title:
--   Col: block Triangular mul Vec mem partial Flag
-- statement:
--   The Col construction uses the block Triangular mul Vec mem partial Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L53-L61

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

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
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.blockTriangular_mulVec_mem_partialFlag {n c i : ℕ} (M : Matrix (Fin (n + c)) (Fin (n + c)) k) (hM : M.BlockTriangular (ob2rGam n))
    {v : Fin (n + c) → k} (hv : v ∈ Loc.Ufl k n c i) : M.mulVec v ∈ Loc.Ufl k n c i := by sorry
