-- Prove2me | Theorems.hex_0c.hex_11.Thm_Formalism_L2_Col_clPf_S_mulL
-- name    : Formalism.L2.Col.clPf_S_mulL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:26:48.836317+00:00
-- url     : https://prove2.me/theorems/0c11d6c2-eb1a-53e8-be96-dffa821dbddc
-- title:
--   Col: cl Pf S mul L
-- statement:
--   The Col construction uses the cl Pf S mul L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L237-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L237-L254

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

theorem Formalism.L2.Col.clPf_S_mulL (hr : k₀ + rS < r) {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) {G X : ℕ → ℕ → k}
    (hG : clPfPat k₀ rS r t N N G) (hX : clPfPat k₀ rS r t N A X) :
    clPfS k₀ r (clPfMul N G X) = clPfS k₀ r G + clPfS k₀ r X := by sorry
