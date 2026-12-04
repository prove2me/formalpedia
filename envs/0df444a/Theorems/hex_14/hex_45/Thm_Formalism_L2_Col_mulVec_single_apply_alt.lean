-- Prove2me | Theorems.hex_14.hex_45.Thm_Formalism_L2_Col_mulVec_single_apply_alt
-- name    : Formalism.L2.Col.mulVec_single_apply_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:59.999467+00:00
-- url     : https://prove2.me/theorems/14450d83-ad08-590d-93e0-5fb74bfcd0cc
-- title:
--   Col: mul Vec single apply alt
-- statement:
--   The Col construction uses the mul Vec single apply alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L90-L91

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

theorem Formalism.L2.Col.mulVec_single_apply_alt {N : ℕ} (A : Matrix (Fin N) (Fin N) E) (l s : Fin N) : A.mulVec (Pi.single s 1) l = A l s := by sorry
