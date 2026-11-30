-- Prove2me | Theorems.hex_07.hex_f8.Thm_GlobalTheory_CompanionTheory_SwapRoot_cM_conj_int
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cM_conj_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:04.696121+00:00
-- url     : https://prove2.me/theorems/07f8c17a-f81e-5b9e-a58f-dd7c7017ab9a
-- title:
--   Swap Root: c M conj int
-- statement:
--   The Swap Root construction uses the c M conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L24-L37

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_b5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.SwapRoot.cM_conj_int {n : ℕ} (c : Fin 2 → Fin n) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : ∀ p r, Valued.v (P p r) ≤ 1) (b d : Fin n) :
    Valued.v ((cM L c * P * (cM L c)ᵀ) b d) ≤ 1 := by sorry
