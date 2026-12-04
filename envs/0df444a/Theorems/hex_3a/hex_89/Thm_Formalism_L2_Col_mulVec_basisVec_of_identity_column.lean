-- Prove2me | Theorems.hex_3a.hex_89.Thm_Formalism_L2_Col_mulVec_basisVec_of_identity_column
-- name    : Formalism.L2.Col.mulVec_basisVec_of_identity_column
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:42:46.801216+00:00
-- url     : https://prove2.me/theorems/3a8914be-3513-5661-848b-6a8c638ae2d5
-- title:
--   Col: mul Vec basis Vec of identity column
-- statement:
--   The Col construction uses the mul Vec basis Vec of identity column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L135-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L135-L149

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.mulVec_basisVec_of_identity_column {N : ℕ} (M : Matrix (Fin N) (Fin N) E) {i : ℕ} (hcol : ∀ (l : Fin N) (hi : i < N), M l ⟨i, hi⟩ = if l.1 = i then 1 else 0) :
    M.mulVec (Loc.eN E N i) = Loc.eN E N i := by sorry
