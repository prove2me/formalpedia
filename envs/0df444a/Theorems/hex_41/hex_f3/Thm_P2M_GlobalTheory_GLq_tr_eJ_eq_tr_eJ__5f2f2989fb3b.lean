-- Prove2me | Theorems.hex_41.hex_f3.Thm_P2M_GlobalTheory_GLq_tr_eJ_eq_tr_eJ__5f2f2989fb3b
-- name    : P2M_GlobalTheory_GLq_tr_eJ_eq_tr_eJ__5f2f2989fb3b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:46:33.980086+00:00
-- url     : https://prove2.me/theorems/41f3c19e-4f24-4dcb-bd4b-3a4411ec4458
-- title:
--   P2 M Global Theory GLq tr e J eq tr e J  5f2f2989fb3b: P2 M Global Theory GLq tr e J eq tr e J  5f2f2989fb3b
-- statement:
--   The P2 M Global Theory GLq tr e J eq tr e J  5f2f2989fb3b construction uses the P2 M Global Theory GLq tr e J eq tr e J  5f2f2989fb3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTracePatternIdempotentExchange.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTracePatternIdempotentExchange.lean#L13-L27

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
import Definitions.hex_10.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumGraphEqSumEntN
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern
import Definitions.hex_fb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq

theorem P2M_GlobalTheory_GLq_tr_eJ_eq_tr_eJ__5f2f2989fb3b : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 →
    ∀ (N k s : ℕ), N = k + 2 * s + 1 → ∀ χ : Gn g N → ℂ, IsClass χ →
      tr (eJ g N k s ψ) χ = tr (eJ' g N k ψ) χ := by sorry

alias «GlobalTheory».«GLq».«tr_eJ_eq_tr_eJ'» := P2M_GlobalTheory_GLq_tr_eJ_eq_tr_eJ__5f2f2989fb3b
