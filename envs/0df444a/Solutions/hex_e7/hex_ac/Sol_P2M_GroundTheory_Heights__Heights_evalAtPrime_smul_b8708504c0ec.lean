-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_evalAtPrime_smul_b8708504c0ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:12.248417+00:00
-- url     : https://prove2.me/submissions/52cf62da-6a63-4ca6-9f81-642b2833b095

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (h : IsOver ρ w x) {c : ℂ} (hc : c ≠ 0)
    (y : HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal) :
    evalAtPrime (h.smul hc) y = evalAtPrime h y := by
  obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective y
  rw [evalAtPrime_mk, evalAtPrime_mk, evalAt_smul ρ ((mem_homogeneousSubmodule _ _).1 z.num.2),
    evalAt_smul ρ ((mem_homogeneousSubmodule _ _).1 z.den.2),
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]
end GroundTheory.Heights₂.Heights
