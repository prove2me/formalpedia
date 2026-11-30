-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Lift.one_tmul_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:40.264422+00:00
-- url     : https://prove2.me/submissions/926b1508-5b77-4b8d-b9b4-fe4b54fe4ea1

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Lift
theorem _root_.solution (σ : L →+* ℂ) (a : 𝓞 L) (e : E) :
    (1 : ComplexAt σ) ⊗ₜ[𝓞 L] (a • e) = σ (a : L) • ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] e) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_def, complex_smul_def]
end GlobalTheory.CompanionTheory.Ar.Lines.Lift
