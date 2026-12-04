-- Prove2me | Theorems.hex_25.hex_48.Thm_Formalism_L2_Col_ciConjPiG_notMem_sq
-- name    : Formalism.L2.Col.ciConjPiG_notMem_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:32.110235+00:00
-- url     : https://prove2.me/theorems/2548df92-4017-5511-8461-6fe05387d545
-- title:
--   Col: ci Conj Pi G not Mem sq
-- statement:
--   The Col construction uses the ci Conj Pi G not Mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L43-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L43-L86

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

theorem Formalism.L2.Col.ciConjPiG_notMem_sq (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vG i) :
    X.conjO (Pr.piG i) ∉ P.asIdeal ^ 2 := by sorry
