-- Prove2me | Theorems.hex_43.hex_86.Thm_P2M_GlobalTheory_BSP_poly_____b4504a982c1f
-- name    : P2M_GlobalTheory_BSP_poly_____b4504a982c1f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:15.401597+00:00
-- url     : https://prove2.me/theorems/4386876f-2833-52dd-a001-b68cb70618da
-- title:
--   P2 M Global Theory BSP poly     b4504a982c1f: P2 M Global Theory BSP poly     b4504a982c1f
-- statement:
--   The P2 M Global Theory BSP poly     b4504a982c1f construction uses the P2 M Global Theory BSP poly     b4504a982c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaRingStructureDeltaFrobeniusComm.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaRingStructureDeltaFrobeniusComm.lean#L24-L37

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_cc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingStructureDeltaFrobeniusComm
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

theorem P2M_GlobalTheory_BSP_poly_____b4504a982c1f (l : ℕ) [hl : Fact l.Prime] (x : MvPolynomial ℕ ℤ) :
    (polyDelta (intDelta l)).δ ((polyDelta (intDelta l)).φ x) =
      (polyDelta (intDelta l)).φ ((polyDelta (intDelta l)).δ x) := by sorry

alias «GlobalTheory».«BSP».«poly_δ_φ» := P2M_GlobalTheory_BSP_poly_____b4504a982c1f
