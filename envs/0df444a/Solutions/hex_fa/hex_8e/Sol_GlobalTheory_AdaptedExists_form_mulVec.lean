-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.form_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:34:51.100152+00:00
-- url     : https://prove2.me/submissions/85ac7e34-8a13-4c9b-8649-e82863788922

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
theorem solution {k l : Type} [Fintype k] [Fintype l] (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) k E)
    (B : Matrix (Fin n) l E) (x : k → E) (y : l → E) :
    star (A *ᵥ x) ⬝ᵥ (J *ᵥ (B *ᵥ y)) = star x ⬝ᵥ ((Aᴴ * J * B) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
