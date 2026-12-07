-- Prove2me | Theorems.hex_46.hex_13.Thm_P2M_GlobalTheory_BSP_isUnit___of_I_eq_span_6d2bafdce742
-- name    : P2M_GlobalTheory_BSP_isUnit___of_I_eq_span_6d2bafdce742
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:59.66531+00:00
-- url     : https://prove2.me/theorems/46130395-2d6e-5bbf-9a10-cc91d027dbd2
-- title:
--   P2 M Global Theory BSP is Unit   of I eq span 6d2bafdce742: P2 M Global Theory BSP is Unit   of I eq span 6d2bafdce742
-- statement:
--   The P2 M Global Theory BSP is Unit   of I eq span 6d2bafdce742 construction uses the P2 M Global Theory BSP is Unit   of I eq span 6d2bafdce742 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDeltaOfPrismIdealEqSpan.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDeltaOfPrismIdealEqSpan.lean#L10-L49

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaMemIdealPowOfMemPowSuccStatement
import Definitions.hex_10.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMemStatement
import Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpan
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
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP_isUnit___of_I_eq_span_6d2bafdce742 : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B : Obj l R) (d : B.A),
    B.I = Ideal.span {d} → IsUnit (B.D.δ d) := by sorry

alias «GlobalTheory».«BSP».«isUnit_δ_of_I_eq_span» := P2M_GlobalTheory_BSP_isUnit___of_I_eq_span_6d2bafdce742
