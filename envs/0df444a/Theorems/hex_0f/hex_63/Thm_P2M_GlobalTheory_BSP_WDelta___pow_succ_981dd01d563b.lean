-- Prove2me | Theorems.hex_0f.hex_63.Thm_P2M_GlobalTheory_BSP_WDelta___pow_succ_981dd01d563b
-- name    : P2M_GlobalTheory_BSP_WDelta___pow_succ_981dd01d563b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:22.364655+00:00
-- url     : https://prove2.me/theorems/0f6398d0-faeb-5f97-8b8f-5e8e0f905b47
-- title:
--   P2 M Global Theory BSP WDelta   pow succ 981dd01d563b: P2 M Global Theory BSP WDelta   pow succ 981dd01d563b
-- statement:
--   The P2 M Global Theory BSP WDelta   pow succ 981dd01d563b construction uses the P2 M Global Theory BSP WDelta   pow succ 981dd01d563b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L14-L25

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDelta
variable {l : ℕ} {A : Type} [CommRing A]

theorem P2M_GlobalTheory_BSP_WDelta___pow_succ_981dd01d563b (D : Delta l A) (z : A) (m : ℕ) :
    ∃ c, D.δ (z ^ (m + 1)) = ((m + 1 : ℕ) : A) * z ^ (l * m) * D.δ z + (l : A) * D.δ z ^ 2 * c := by sorry

alias «GlobalTheory».«BSP».«WDelta».«δ_pow_succ» := P2M_GlobalTheory_BSP_WDelta___pow_succ_981dd01d563b
