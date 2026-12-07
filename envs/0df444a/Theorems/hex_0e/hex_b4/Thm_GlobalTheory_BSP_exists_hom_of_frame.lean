-- Prove2me | Theorems.hex_0e.hex_b4.Thm_GlobalTheory_BSP_exists_hom_of_frame
-- name    : GlobalTheory.BSP.exists_hom_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:27:20.931134+00:00
-- url     : https://prove2.me/theorems/0eb40d6c-d474-5c2f-9dbf-6c9f4ab9cf99
-- title:
--   BSP: exists hom of frame
-- statement:
--   The BSP construction uses the exists hom of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinHomOfUniformizerFrame.lean#L127-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinHomOfUniformizerFrame.lean#L127-L172

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanSingletonClosedOfBoundedTorsionStatement
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingletonStatement
import Definitions.hex_c3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImageStatement
import Definitions.hex_d3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomOfIsAdicCompleteStatement
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorLiftOfIsAdicCompleteStatement
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorRingHomEqOfSubMemStatement
import Definitions.hex_4e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinHomOfUniformizerFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.exists_hom_of_frame : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Obj l ↥(OL K)) (d v : C.A),
    IsFrame bk C d v → C.D.δ v = 0 → ∃ g : Hom bk.prism C, BK.hf g X = v := by sorry
