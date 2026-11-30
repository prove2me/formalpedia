-- Prove2me | Theorems.hex_01.hex_81.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_sR_conj_val
-- name    : GlobalTheory.CompanionTheory.SwapRoot.Torus.sR_conj_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:24:55.929153+00:00
-- url     : https://prove2.me/theorems/01813ed7-10d0-5388-aa14-4045e6cf580a
-- title:
--   Torus: s R conj val
-- statement:
--   The Torus construction uses the s R conj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L111-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L111-L133

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConj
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Torus
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.Torus.sR_conj_val (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (t : GU σ n) (d : Fin n → L)
    (ht : ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal d) :
    (((sR σ hσ a h * t * sR σ hσ a h : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal (dS a h d) := by sorry
