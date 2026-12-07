-- Prove2me | Theorems.hex_00.hex_8d.Thm_GlobalTheory_PMon_ratio_holds
-- name    : GlobalTheory.PMon.ratio_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:10.840026+00:00
-- url     : https://prove2.me/theorems/008d28db-f415-57b2-8e27-d8055470ff76
-- title:
--   PMon: ratio holds
-- statement:
--   The PMon construction uses the ratio holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrisPlusFrobEigenvectorRatioPadic.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrisPlusFrobEigenvectorRatioPadic.lean#L12-L12

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_23.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioIntegral
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrisPlusFrobEigenvectorRatioPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.ratio_holds : Ratio := by sorry
