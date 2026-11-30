-- Prove2me | solution 1 for GlobalTheory.ScalLeft.sub_mem_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:03:05.554712+00:00
-- url     : https://prove2.me/submissions/b3272a56-af98-459b-afe3-9e8059824767

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
namespace GlobalTheory.ScalLeft
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) {σ : Representation ℂ G W}
    (φ : (subQuot S T).Equiv σ) (z : G) (c : ℂ) (hz : ∀ x, σ z x = c • x) (v : V)
    (hv : v ∈ S.toSubmodule) : ρ z v - c • v ∈ T.toSubmodule := by
  let w : S.toSubmodule := ⟨v, hv⟩
  have h1 : φ.toLinearEquiv (subQuot S T z (Submodule.Quotient.mk w)) =
      φ.toLinearEquiv (c • Submodule.Quotient.mk w) := by
    rw [map_smul]
    have := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap z (Submodule.Quotient.mk w)
    refine this.trans ?_
    exact hz _
  have h2 := φ.toLinearEquiv.injective h1
  change Submodule.Quotient.mk (S.toRepresentation z w) = Submodule.Quotient.mk (c • w) at h2
  rw [Submodule.Quotient.eq] at h2
  exact h2
end GlobalTheory.ScalLeft
