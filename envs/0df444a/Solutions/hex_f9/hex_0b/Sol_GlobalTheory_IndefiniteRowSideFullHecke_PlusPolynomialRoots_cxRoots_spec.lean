-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.cxRoots_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:22.411255+00:00
-- url     : https://prove2.me/submissions/1cff2cdb-8348-4c16-8f41-348cfe15de59

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
variable {r : ℕ}
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
theorem _root_.solution (τ : E →+* ℂ) (P : PPol σ r) : P.1.map τ = ∏ i, (X - C (cxRoots τ P i)) :=
  (exists_roots (P.2.1.map τ) ((natDegree_map_eq_of_injective τ.injective _).trans P.2.2.2.1)).choose_spec
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
