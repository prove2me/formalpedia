-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.exists_isTorusMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:26.368769+00:00
-- url     : https://prove2.me/submissions/f7079572-e7e3-4654-9147-0584ae9dc66f

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
theorem _root_.solution (P : PPol σ r) : ∃ dta dtf dt, IsTorusMeas P dta dtf dt :=
  haveI := isLattice_stdLattice (E := Fld P) (n := 1)
  ⟨_, _, exists_isRestrictedProd (star' P) (one₁ P) (stdLattice (Fld P) 1)⟩
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
