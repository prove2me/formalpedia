-- Prove2me | solution 1 for GlobalTheory.T.integral_witt_element_of_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:44.367909+00:00
-- url     : https://prove2.me/submissions/e31e0bb7-26f0-42d7-bc85-bae11f0f4f6d

import Mathlib
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_af.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluationStatement
import Theorems.hex_b6.hex_4e.Thm_GlobalTheory_BSP_ainf_inter_OE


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
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), ∀ w ∈ bk.OE, ∀ a : Ainf l, w = inclW l a → ∃ s : bk.S, a = bk.ev s := by
  first | exact @GlobalTheory.BSP.ainf_inter_OE | exact GlobalTheory.BSP.ainf_inter_OE | (intros; apply GlobalTheory.BSP.ainf_inter_OE <;> assumption)
end _root_.GlobalTheory.T
