-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_rev_outer_b77b17b0f10d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:03.164751+00:00
-- url     : https://prove2.me/submissions/2394f6a1-4b71-4ce1-81ae-20d648c8b498

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {R : Type*} [Ring R] {n m : ℕ} {G W : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
theorem _root_.solution (i : Fin n) (hi : Outer m i) (h2 : 2 * m ≤ n) : Outer m (Fin.rev i) := by
  have hil := i.isLt
  unfold Outer at hi ⊢
  rw [Fin.val_rev]
  omega
end GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
