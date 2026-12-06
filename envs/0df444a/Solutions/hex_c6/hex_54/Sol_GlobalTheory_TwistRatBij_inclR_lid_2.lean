-- Prove2me | solution 2 for GlobalTheory.TwistRatBij.inclR_lid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:41.926478+00:00
-- url     : https://prove2.me/submissions/a3a536de-2a1d-4bb8-bc3a-cc431ab52560

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryRationalDiagonalHomBijective
import Theorems.hex_aa.hex_48.Thm_GlobalTheory_TwistRatBij_inclR_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TwistRatBij
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.TwistRatBij
theorem _root_.solution (x : F ⊗[F] E) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR F (Algebra.TensorProduct.lid F E x) = x := by
  rw [inclR_eq]; exact (Algebra.TensorProduct.lid F E).symm_apply_apply x
end GlobalTheory.TwistRatBij
