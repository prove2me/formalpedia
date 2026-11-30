-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.isCompact_isInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:57:48.998701+00:00
-- url     : https://prove2.me/submissions/eb8b5e66-3bc5-4f3f-8a1f-1c96b19977df

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_18.hex_9e.Thm_GlobalTheory_CompanionTheory_IwGLV_isCompact_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) :
    IsCompact {m : Matrix (Fin n) (Fin n) L | IsInt m} := by
  have hc := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_le h
  have : {m : Matrix (Fin n) (Fin n) L | IsInt m} = Set.univ.pi fun _ : Fin n => Set.univ.pi
      fun _ : Fin n => {x : L | Valued.v x ≤ 1} := by
    ext m
    exact ⟨fun hm i _ j _ => hm i j, fun hm i j => hm i trivial j trivial⟩
  rw [this]
  exact hc
end GlobalTheory.CompanionTheory.IwGLV
