-- Prove2me | solution 2 for GlobalTheory.T.eventually_hermitian_integrally_congruent_cmExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:25.956198+00:00
-- url     : https://prove2.me/submissions/d37fd2b6-306d-4edb-90ae-87739f335db6

import Mathlib
import Definitions.hex_31.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExt
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExtStatement
import Theorems.hex_73.hex_44.Thm_GlobalTheory_HermCongAlmostAll_eventually_congr_int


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J J' : Matrix (Fin n) (Fin n) E), IsHermND σ J → IsHermND σ J' → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ u : GL (Fin n) (Fv F v ⊗[F] E), Formalism.UG.cT (sigR (Fv F v) σ) u.1 * JR (Fv F v) J * u.1 = JR (Fv F v) J' ∧ ∀ y, u.1 *ᵥ y ∈ latLoc F (stdLattice E n) v ↔ y ∈ latLoc F (stdLattice E n) v := by
  first | exact @GlobalTheory.HermCongAlmostAll.eventually_congr_int | exact GlobalTheory.HermCongAlmostAll.eventually_congr_int | (intros; apply GlobalTheory.HermCongAlmostAll.eventually_congr_int <;> assumption)
end _root_.GlobalTheory.T
