-- Prove2me | Theorems.hex_0e.hex_9c.Thm_P2M_GlobalTheory_BSP_LSq___mem_of_mem_sq_957832d95804
-- name    : P2M_GlobalTheory_BSP_LSq___mem_of_mem_sq_957832d95804
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:03.745246+00:00
-- url     : https://prove2.me/theorems/0e9cba76-812b-5d1e-b05d-311abade8f95
-- title:
--   P2 M Global Theory BSP LSq   mem of mem sq 957832d95804: P2 M Global Theory BSP LSq   mem of mem sq 957832d95804
-- statement:
--   The P2 M Global Theory BSP LSq   mem of mem sq 957832d95804 construction uses the P2 M Global Theory BSP LSq   mem of mem sq 957832d95804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L55-L70

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMem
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LSq

theorem P2M_GlobalTheory_BSP_LSq___mem_of_mem_sq_957832d95804 (l : ℕ) [hl : Fact l.Prime] {A : Type} [CommRing A] (D : Delta l A) (m : Ideal A)
    (hlm : (l : A) ∈ m) {x : A} (hx : x ∈ m ^ 2) : D.δ x ∈ m := by sorry

alias «GlobalTheory».«BSP».«LSq».«δ_mem_of_mem_sq» := P2M_GlobalTheory_BSP_LSq___mem_of_mem_sq_957832d95804
