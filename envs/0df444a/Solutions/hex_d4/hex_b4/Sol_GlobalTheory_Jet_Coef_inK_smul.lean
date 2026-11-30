-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.inK_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:57:23.624678+00:00
-- url     : https://prove2.me/submissions/68c7d071-e8e6-434d-9e1c-43ffb7ad9b9a

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) (t : ℝ) : inK ε ((t : ℂ) • X) := by
  obtain ⟨h1, h2⟩ : Formalism.REAL.inG ε X ∧ X * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * X := hX
  have h1' : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := h1
  show (((t : ℂ) • X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * ((t : ℂ) • X) = 0) ∧
    ((t : ℂ) • X) * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * ((t : ℂ) • X)
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, h1', smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h2]
end GlobalTheory.Jet.Coef
