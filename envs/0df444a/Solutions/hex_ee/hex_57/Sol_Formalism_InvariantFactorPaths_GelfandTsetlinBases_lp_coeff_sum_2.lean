-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.lp_coeff_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:00.70759+00:00
-- url     : https://prove2.me/submissions/ec41e450-7763-44f8-940d-1801861a5f14

import Mathlib
import Definitions.hex_58.hex_5a.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementE
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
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
variable {A : Type*} [CommRing A] [IsDomain A]
omit [IsDomain A]
theorem solution {κ : Type*} (s : Finset κ) (f : κ → LaurentPolynomial A) (j : ℤ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
