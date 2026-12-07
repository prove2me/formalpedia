-- Prove2me | Theorems.hex_11.hex_d3.Thm_P2M_GlobalTheory_BSP_Height_mem_nonZeroDivisors_of_associated__76297d2f67ed
-- name    : P2M_GlobalTheory_BSP_Height_mem_nonZeroDivisors_of_associated__76297d2f67ed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:48:49.187955+00:00
-- url     : https://prove2.me/theorems/11d38ea7-8193-5dd0-84c3-58dd1f26e182
-- title:
--   P2 M Global Theory BSP Height mem non Zero Divisors of associated  76297d2f67ed: P2 M Global Theory BSP Height mem non Zero Divisors of associated  76297d2f67ed
-- statement:
--   The P2 M Global Theory BSP Height mem non Zero Divisors of associated  76297d2f67ed construction uses the P2 M Global Theory BSP Height mem non Zero Divisors of associated  76297d2f67ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscPeriodComparisonMatrixMul.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscPeriodComparisonMatrixMul.lean#L13-L16

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_a8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisMatrixMapCancelLeftStatement
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLeStatement
import Definitions.hex_19.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinTwoHomsERegularAssociatedStatement
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscPeriodComparisonMatrixMul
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.Height

theorem P2M_GlobalTheory_BSP_Height_mem_nonZeroDivisors_of_associated__76297d2f67ed {R : Type} [CommRing R] {a b : R} (h : Associated a b)
    (ha : a ∈ nonZeroDivisors R) : b ∈ nonZeroDivisors R := by sorry

alias «GlobalTheory».«BSP».«Height».«mem_nonZeroDivisors_of_associated'» := P2M_GlobalTheory_BSP_Height_mem_nonZeroDivisors_of_associated__76297d2f67ed
