-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SwapRoot.rootHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:19.683187+00:00
-- url     : https://prove2.me/submissions/cd8bab5f-cb41-497e-8ff9-faa9fb892b01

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
theorem solution (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (g : GL (Fin 2) L) :
    (((rootHom σ hσ a h g : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      blockM a h (g : Matrix (Fin 2) (Fin 2) L) (partner σ g) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold partner; first | rfl | simp_all | ring | omega | grind | aesop)
