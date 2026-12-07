-- Prove2me | Theorems.hex_3e.hex_db.Thm_P2M_GlobalTheory_BSP_hf_X___and_str_4b15f98d8422
-- name    : P2M_GlobalTheory_BSP_hf_X___and_str_4b15f98d8422
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:17.487961+00:00
-- url     : https://prove2.me/theorems/3edb04d6-8e15-53ae-b0b4-3db31b51503e
-- title:
--   P2 M Global Theory BSP hf X   and str 4b15f98d8422: P2 M Global Theory BSP hf X   and str 4b15f98d8422
-- statement:
--   The P2 M Global Theory BSP hf X   and str 4b15f98d8422 construction uses the P2 M Global Theory BSP hf X   and str 4b15f98d8422 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinHomImageXDeltaZeroLiftsUniformizer.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinHomImageXDeltaZeroLiftsUniformizer.lean#L10-L27

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_c0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomImageXDeltaZeroLiftsUniformizer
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

theorem P2M_GlobalTheory_BSP_hf_X___and_str_4b15f98d8422 : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Obj l ↥(OL K)) (g : Hom bk.prism C), C.D.δ (BK.hf g X) = 0 ∧ Ideal.Quotient.mk C.I (BK.hf g X) = C.str (bk.str.symm (Ideal.Quotient.mk _ X)) := by sorry

alias «GlobalTheory».«BSP».«hf_X_δ_and_str» := P2M_GlobalTheory_BSP_hf_X___and_str_4b15f98d8422
