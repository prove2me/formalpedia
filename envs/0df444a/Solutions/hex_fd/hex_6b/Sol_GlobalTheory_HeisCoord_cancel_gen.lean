-- Prove2me | solution 1 for GlobalTheory.HeisCoord.cancel_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:17:19.516975+00:00
-- url     : https://prove2.me/submissions/2f09e068-4abd-40c5-a1ea-022199eda406

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
namespace GlobalTheory.HeisCoord
theorem _root_.solution {R : Type} [CommRing R] (σ : R →+* R) {n : ℕ} {H H' J J' : Matrix (Fin n) (Fin n) R}
    (hH : H * H' = 1) (hJ : J' * J = 1) {v w : Fin n → R}
    (h : Formalism.UG.cT σ H *ᵥ (J *ᵥ v) = Formalism.UG.cT σ H *ᵥ (J *ᵥ w)) : v = w := by
  have h3 : J' * Formalism.UG.cT σ H' * Formalism.UG.cT σ H * J = 1 := by
    rw [Matrix.mul_assoc J', ← Formalism.UG.cT_mul, hH, Formalism.UG.cT_one, Matrix.mul_one, hJ]
  have h4 : ∀ u, (J' * Formalism.UG.cT σ H') *ᵥ (Formalism.UG.cT σ H *ᵥ (J *ᵥ u)) = u := fun u => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
  rw [← h4 v, h, h4]
end GlobalTheory.HeisCoord
