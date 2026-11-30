-- Prove2me | solution 1 for GlobalTheory.T.matrix_units_give_matrix_algebra_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:09:13.209263+00:00
-- url     : https://prove2.me/submissions/f47b8758-3759-46b2-84cb-3001ce8ba391

import Mathlib
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryHaarBallLowerBound
import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_e6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitsGiveMatrixAlgebraIso
import Theorems.hex_fc.hex_ad.Thm_GlobalTheory_MatUnitIso_matrixRingEquiv_of_matrixUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K B : Type) [Field k] [CommRing K] [Ring B] [Algebra k K] [Algebra k B] [FiniteDimensional k B] (n : ℕ) (ι : K →ₐ[k] B), Function.Injective ι → (∀ z x, Commute (ι z) x) → Module.finrank k B = n ^ 2 * Module.finrank k K → ∀ E : Fin n → Fin n → B, (∀ a b c d, E a b * E c d = if b = c then E a d else 0) → ∑ a, E a a = 1 → ∃ Φ : Matrix (Fin n) (Fin n) K ≃+* B, (∀ M, Φ M = ∑ a, ∑ b, ι (M a b) * E a b) ∧ ∀ x a b, ι (Φ.symm x a b) = ∑ c, E c a * x * E b c := by
  first | (exact @GlobalTheory.MatUnitIso.matrixRingEquiv_of_matrixUnits) | (exact GlobalTheory.MatUnitIso.matrixRingEquiv_of_matrixUnits) | (intros; apply GlobalTheory.MatUnitIso.matrixRingEquiv_of_matrixUnits  <;> assumption)
end _root_.GlobalTheory.T
