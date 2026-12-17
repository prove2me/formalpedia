-- Prove2me | Theorems.hex_11.hex_98.Thm_GlobalTheory_ZUnf_secInv_eq_inv_rowGL
-- name    : GlobalTheory.ZUnf.secInv_eq_inv_rowGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:51:20.598484+00:00
-- url     : https://prove2.me/theorems/11980e65-b015-5353-a666-aff798538f96
-- title:
--   ZUnf: sec Inv eq inv row GL
-- statement:
--   The ZUnf construction uses the sec Inv eq inv row GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArchTranslatedSqrtWeightedFunGoodMirabolicTop.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArchTranslatedSqrtWeightedFunGoodMirabolicTop.lean#L29-L37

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
omit [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.ZUnf.secInv_eq_inv_rowGL {y : Fin (m + 1) → Cinf E} (hy : y ∈ GlobalTheory.RSTheta.rowSet E (Fin.last m)) :
    secInv y = (GlobalTheory.RSTheta.rowGL (Fin.last m) y)⁻¹ := by sorry
