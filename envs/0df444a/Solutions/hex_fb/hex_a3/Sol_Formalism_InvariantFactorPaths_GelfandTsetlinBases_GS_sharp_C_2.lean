-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS.sharp_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:23.208053+00:00
-- url     : https://prove2.me/submissions/d84b3275-651b-462f-b4ef-b4a0efc1b527

import Mathlib
import Definitions.hex_e2.hex_70.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_GenSpaceFacts
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
import Definitions.hex_1c.hex_eb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_GenSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS
variable {ι ζ : Type*} {n : ℕ} (isVec : ι → Bool) (S : Set ι) [DecidablePred (· ∈ S)]
variable {A B : Type*} [CommRing A] [CommRing B]
theorem solution (g gi : Matrix (Fin n) (Fin n) A) (c : A) :
    sharpHom (ζ := ζ) isVec S g gi (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
