-- Prove2me | Theorems.hex_07.hex_e0.Thm_Formalism_L2_Col_clPf_blk_mulR
-- name    : Formalism.L2.Col.clPf_blk_mulR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:28.922669+00:00
-- url     : https://prove2.me/theorems/07e03b3e-6769-5781-8db0-ad62574419b8
-- title:
--   Col: cl Pf blk mul R
-- statement:
--   The Col construction uses the cl Pf blk mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L321-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L321-L351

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

theorem Formalism.L2.Col.clPf_blk_mulR (hr : k₀ + rS < r) (ht : 0 < t) {N A : ℕ} (hAN : A ≤ N) {X K : ℕ → ℕ → k}
    (hX : clPfPat k₀ rS r t N A X) (hK : clPfPat k₀ rS r t A A K) {i : ℕ} (hi : r + i * t + t ≤ A) :
    diagonalBlockMatrix r t i (clPfMul A X K) = diagonalBlockMatrix r t i X * diagonalBlockMatrix r t i K := by sorry
