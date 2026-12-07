-- Prove2me | Theorems.hex_1f.hex_24.Thm_GlobalTheory_IwaParab_entry_PMQ
-- name    : GlobalTheory.IwaParab.entry_PMQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:00:43.832292+00:00
-- url     : https://prove2.me/theorems/1f240746-e1cd-5197-82b0-26561f022ad0
-- title:
--   Iwa Parab: entry PMQ
-- statement:
--   The Iwa Parab construction uses the entry PMQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L22-L25

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IwaParab

theorem GlobalTheory.IwaParab.entry_PMQ {R : Type} [CommRing R] {a r : ℕ} (M : Matrix (Fin a) (Fin a) R) (i j : Fin a) :
    (projP R a r * M * (1 - projP R a r)) i j = if (i : ℕ) < r ∧ r ≤ (j : ℕ) then M i j else 0 := by sorry
