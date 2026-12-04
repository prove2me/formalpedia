-- Prove2me | solution 1 for GlobalTheory.T.finite_map_closed_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:06.392292+00:00
-- url     : https://prove2.me/submissions/5c9f4423-766c-4957-97ac-6fd1bb8f85d6

import Mathlib
import Definitions.hex_a9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibre
import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMapClosedFibreStatement
import Theorems.hex_99.hex_ef.Thm_GlobalTheory_fibre_finite_isClosed_of_affine_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) (V : X.Opens), IsAffineOpen V → IsAffineOpen (f ⁻¹ᵁ V) → (letI := (f.app V).hom.toAlgebra; Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V)) → ∀ (x : X), x ∈ V → IsClosed ({x} : Set X) → (f.base ⁻¹' {x}).Finite ∧ ∀ y : Y, f.base y = x → IsClosed ({y} : Set Y) := by
  first | exact @GlobalTheory.fibre_finite_isClosed_of_affine_finite | exact GlobalTheory.fibre_finite_isClosed_of_affine_finite | (intros; apply GlobalTheory.fibre_finite_isClosed_of_affine_finite <;> assumption)
end _root_.GlobalTheory.T
