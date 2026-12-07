-- Prove2me | Theorems.hex_3d.hex_67.Thm_GlobalTheory_BSP_ComplLD_regular_and_torsion_bounded
-- name    : GlobalTheory.BSP.ComplLD.regular_and_torsion_bounded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:45:54.570815+00:00
-- url     : https://prove2.me/theorems/3d67aef2-2f10-5e4a-8a47-a469e0f94ddc
-- title:
--   Compl LD: regular and torsion bounded
-- statement:
--   The Compl LD construction uses the regular and torsion bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdicCompletionRegularAndTorsionBounded.lean#L24-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdicCompletionRegularAndTorsionBounded.lean#L24-L84

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowOfMulMemPowBoundedTorsionStatement
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionRegularAndTorsionBounded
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.ComplLD

theorem GlobalTheory.BSP.ComplLD.regular_and_torsion_bounded : ∀ (l : ℕ) [Fact l.Prime] (L : Type) [CommRing L] (Q : Type) [CommRing Q] (i : L →+* Q) (d : L) (N : ℕ), d ∈ nonZeroDivisors L → (∀ (x : L) (m : ℕ), (l : L) ^ m * x ∈ Ideal.span {d} → (l : L) ^ N * x ∈ Ideal.span {d}) → IsCompl i (Ideal.span {(l : L)} ⊔ Ideal.span {d}) → i d ∈ nonZeroDivisors Q ∧ ∀ (x : Q) (m : ℕ), (l : Q) ^ m * x ∈ Ideal.span {i d} → (l : Q) ^ N * x ∈ Ideal.span {i d} := by sorry
