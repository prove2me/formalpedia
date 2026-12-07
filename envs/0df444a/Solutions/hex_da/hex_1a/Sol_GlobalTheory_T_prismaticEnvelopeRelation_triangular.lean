-- Prove2me | solution 1 for GlobalTheory.T.prismaticEnvelopeRelation_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:38.11191+00:00
-- url     : https://prove2.me/submissions/fc85dac0-2ff0-4311-bdd4-4d9d65d9d72e

import Mathlib
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticEnvelopeRelationTriangular
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticEnvelopeRelationTriangularStatement
import Theorems.hex_48.hex_50.Thm_GlobalTheory_EnvShape_envRel_triangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (J : Ideal A) (d p : A), (l : A) ∈ J → d ∈ J → IsUnit (D.δ d) → ∀ i, ∃ (v : Aˣ) (a b : MvPolynomial ℕ A), a ∈ MvPolynomial.supported A (Set.Iio i) ∧ b ∈ MvPolynomial.supported A (Set.Iio i) ∧ envRel D d p i - (MvPolynomial.C (v : A) * MvPolynomial.X i ^ l + a * MvPolynomial.X i + b) ∈ J.map (MvPolynomial.C : A →+* MvPolynomial ℕ A) := by
  first | exact @GlobalTheory.EnvShape.envRel_triangular | exact GlobalTheory.EnvShape.envRel_triangular | (intros; apply GlobalTheory.EnvShape.envRel_triangular <;> assumption)
end _root_.GlobalTheory.T
