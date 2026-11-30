-- Prove2me | solution 1 for GlobalTheory.NoInvPairing.admissible_discreteSeries_harishChandraModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:05:37.878143+00:00
-- url     : https://prove2.me/submissions/51ea9b54-3b8e-4a94-967c-68d7ab23a8fd

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)
namespace GlobalTheory.NoInvPairing
theorem _root_.solution (X : ProvA) (hUnit : admQ5 X) (r s : ℕ) (h : 1 ≤ r + s) (lam' : Ix r s → ℚ) :
    AdmGK (X.ds r s lam').HK :=
  (((hUnit r s h).1 (X.ds r s lam').U ⟨(X.ds r s lam').nontriv, (X.ds r s lam').irred⟩).2.2 _
    (X.ds r s lam').ι ⟨(X.ds r s lam').ι_inj, (X.ds r s lam').ι_range, (X.ds r s lam').der⟩).1
end GlobalTheory.NoInvPairing
