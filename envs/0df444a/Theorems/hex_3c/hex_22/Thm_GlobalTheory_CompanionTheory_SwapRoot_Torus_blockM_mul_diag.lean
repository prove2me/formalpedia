-- Prove2me | Theorems.hex_3c.hex_22.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_blockM_mul_diag
-- name    : GlobalTheory.CompanionTheory.SwapRoot.Torus.blockM_mul_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:16.607566+00:00
-- url     : https://prove2.me/theorems/3c2279ba-42f0-5eaa-bfca-bdfdff4b222a
-- title:
--   Torus: block M mul diag
-- statement:
--   The Torus construction uses the block M mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L15-L47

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

theorem GlobalTheory.CompanionTheory.SwapRoot.Torus.blockM_mul_diag (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y X' Y' : Matrix (Fin 2) (Fin 2) L) (d d' : Fin n → L)
    (hI : ∀ p r, X p r * d (cI n a h r) = d' (cI n a h p) * X' p r)
    (hJ : ∀ p r, Y p r * d (cJ n a h r) = d' (cJ n a h p) * Y' p r)
    (hO : ∀ b, (∀ p, b ≠ cI n a h p) → (∀ p, b ≠ cJ n a h p) → d b = d' b) :
    blockM a h X Y * Matrix.diagonal d = Matrix.diagonal d' * blockM a h X' Y' := by sorry
