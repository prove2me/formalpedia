-- Prove2me | Theorems.hex_24.hex_bf.Thm_GlobalTheory_CongIndex_measure_Kset_le
-- name    : GlobalTheory.CongIndex.measure_Kset_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:44.729164+00:00
-- url     : https://prove2.me/theorems/24bf2bab-eab1-5642-a61c-a4ede17436e6
-- title:
--   Cong Index: measure Kset le
-- statement:
--   The Cong Index construction uses the measure Kset le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L173-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L173-L214

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongIndex

theorem GlobalTheory.CongIndex.measure_Kset_le : ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] (g : ℕ), 1 ≤ g → μf I.Kset ≤ (g : ENNReal) ^ (2 * (I.n ^ 2 * I.f)) * μf (I.Kg g) ∧ 0 < μf (I.Kg g) ∧ μf I.Kset < ⊤ := by sorry
