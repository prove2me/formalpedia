-- Prove2me | solution 2 for GlobalTheory.T.charpoly_unitary_eq_conjugateReciprocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:00.985868+00:00
-- url     : https://prove2.me/submissions/6b5fd244-9086-4db0-a876-0d3cfa654dc6

import Mathlib
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocal
import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_1e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharpolyUnitaryEqConjugateReciprocalStatement
import Theorems.hex_2e.hex_2e.Thm_GlobalTheory_TrEll_charpoly_eq_sharp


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ γ : GRat σ J, γ.1.1.charpoly = sharp σ n γ.1.1.charpoly := by
  first | exact @GlobalTheory.TrEll.charpoly_eq_sharp | exact GlobalTheory.TrEll.charpoly_eq_sharp | (intros; apply GlobalTheory.TrEll.charpoly_eq_sharp <;> assumption)
end _root_.GlobalTheory.T
