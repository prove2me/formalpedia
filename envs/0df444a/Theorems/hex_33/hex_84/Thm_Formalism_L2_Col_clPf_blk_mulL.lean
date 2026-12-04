-- Prove2me | Theorems.hex_33.hex_84.Thm_Formalism_L2_Col_clPf_blk_mulL
-- name    : Formalism.L2.Col.clPf_blk_mulL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:04.999223+00:00
-- url     : https://prove2.me/theorems/33841fd8-5a77-5098-bca8-aaddb63ae856
-- title:
--   Col: cl Pf blk mul L
-- statement:
--   The Col construction uses the cl Pf blk mul L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L289-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L289-L319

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

theorem Formalism.L2.Col.clPf_blk_mulL (hr : k₀ + rS < r) (ht : 0 < t) {N A : ℕ} (hAN : A ≤ N) {G X : ℕ → ℕ → k}
    (hG : clPfPat k₀ rS r t N N G) (hX : clPfPat k₀ rS r t N A X) {i : ℕ} (hi : r + i * t + t ≤ A) :
    diagonalBlockMatrix r t i (clPfMul N G X) = diagonalBlockMatrix r t i G * diagonalBlockMatrix r t i X := by sorry
