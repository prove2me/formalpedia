-- Prove2me | Theorems.hex_42.hex_aa.Thm_GlobalTheory_CompanionTheory_SwapRoot_cM_conj_same
-- name    : GlobalTheory.CompanionTheory.SwapRoot.cM_conj_same
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:27:46.039557+00:00
-- url     : https://prove2.me/theorems/42aadd69-749a-49da-a911-fcdd37e740c6
-- title:
--   Swap Root: c M conj same
-- statement:
--   The Swap Root construction uses the c M conj same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L301-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L301-L304

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.cM_conj_same {c : Fin 2 → Fin n} (hc : Function.Injective c) (P : Matrix (Fin 2) (Fin 2) L) (p r : Fin 2) :
    (cM L c * P * (cM L c)ᵀ) (c p) (c r) = P p r := by sorry
