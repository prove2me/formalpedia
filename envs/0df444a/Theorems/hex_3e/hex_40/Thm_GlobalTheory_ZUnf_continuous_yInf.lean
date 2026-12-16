-- Prove2me | Theorems.hex_3e.hex_40.Thm_GlobalTheory_ZUnf_continuous_yInf
-- name    : GlobalTheory.ZUnf.continuous_yInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:52:43.699752+00:00
-- url     : https://prove2.me/theorems/3e40b18a-4dad-5a76-800a-44cddd68c104
-- title:
--   ZUnf: continuous y Inf
-- statement:
--   The ZUnf construction uses the continuous y Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArchTranslatedSqrtWeightedFunGoodMirabolicTop.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArchTranslatedSqrtWeightedFunGoodMirabolicTop.lean#L39-L41

import Mathlib
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArchTranslatedSqrtWeightedFunGoodMirabolicTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.ZUnf
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}

theorem GlobalTheory.ZUnf.continuous_yInf : Continuous (yInf : GA E (m + 1) → Fin (m + 1) → Cinf E) := by sorry
