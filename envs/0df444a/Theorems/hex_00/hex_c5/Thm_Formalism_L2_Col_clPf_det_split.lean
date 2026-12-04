-- Prove2me | Theorems.hex_00.hex_c5.Thm_Formalism_L2_Col_clPf_det_split
-- name    : Formalism.L2.Col.clPf_det_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:43.607577+00:00
-- url     : https://prove2.me/theorems/00c5dade-603a-5b37-a635-29a7f42437ed
-- title:
--   Col: cl Pf det split
-- statement:
--   The Col construction uses the cl Pf det split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L376-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L376-L395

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

theorem Formalism.L2.Col.clPf_det_split (hr : k₀ + rS < r) (ht : 0 < t) {A J : ℕ} (hA : A = r + J * t) {G : ℕ → ℕ → k}
    (hG : clPfPat k₀ rS r t (A + t) (A + t) G) :
    (clPfTop (A + t) G).det = (clPfTop A G).det * (diagonalBlockMatrix r t J G).det := by sorry
