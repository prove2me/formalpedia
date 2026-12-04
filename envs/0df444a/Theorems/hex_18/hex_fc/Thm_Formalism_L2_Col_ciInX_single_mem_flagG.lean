-- Prove2me | Theorems.hex_18.hex_fc.Thm_Formalism_L2_Col_ciInX_single_mem_flagG
-- name    : Formalism.L2.Col.ciInX_single_mem_flagG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:22:32.253029+00:00
-- url     : https://prove2.me/theorems/18fcee60-daff-5eab-9a07-0db60ee8708f
-- title:
--   Col: ci In X single mem flag G
-- statement:
--   The Col construction uses the ci In X single mem flag G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L440-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L440-L454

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

theorem Formalism.L2.Col.ciInX_single_mem_flagG {k₀ n c s : ℕ} (hfr : c = 0 ∨ k₀ = n) (l' : Fin n) (h1 : l'.1 < s) :
    Loc.inX E n c (Pi.single l' 1) ∈ LocE.flagG P q k₀ n c s := by sorry
