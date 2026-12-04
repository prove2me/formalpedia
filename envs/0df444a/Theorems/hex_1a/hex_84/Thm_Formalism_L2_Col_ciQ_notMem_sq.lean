-- Prove2me | Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
-- name    : Formalism.L2.Col.ciQ_notMem_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:00.633052+00:00
-- url     : https://prove2.me/theorems/1a84d4d1-bcf2-5f73-9373-65df561bca25
-- title:
--   Col: ci Q not Mem sq
-- statement:
--   The Col construction uses the ci Q not Mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L116-L120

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
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.ciQ_notMem_sq (hX : X.Ok) (hPr : Pr.Ok) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vGs) :
    ((qOf w : ℕ) : 𝓞 X.E) ∉ w.asIdeal ^ 2 := by sorry
