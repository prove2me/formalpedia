-- Prove2me | Theorems.hex_02.hex_e9.Thm_Formalism_L2_Col_ciFine_zero
-- name    : Formalism.L2.Col.ciFine_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:31.041486+00:00
-- url     : https://prove2.me/theorems/02e94f1d-e308-5d23-9b55-27a05030234c
-- title:
--   Col: ci Fine zero
-- statement:
--   The Col construction uses the ci Fine zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L731-L736
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L731-L736

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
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

theorem Formalism.L2.Col.ciFine_zero {a n : ℕ} {bl : List ℕ} {A : Matrix (Fin n) (Fin n) E} (hAt : A.BlockTriangular (fun i => fine a bl i.1))
    {l l' : Fin n} (h1 : l'.1 < a) (h2 : l'.1 < l.1) : A l l' = 0 := by sorry
