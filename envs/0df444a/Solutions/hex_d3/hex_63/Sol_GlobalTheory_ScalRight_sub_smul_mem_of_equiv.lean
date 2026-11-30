-- Prove2me | solution 1 for GlobalTheory.ScalRight.sub_smul_mem_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:47.07266+00:00
-- url     : https://prove2.me/submissions/de1ba560-b517-48be-ab29-74a0f634d4fc

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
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
noncomputable section
open GlobalTheory GlobalTheory.ScalRight
namespace GlobalTheory.ScalRight
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ G V} {τ : Representation ℂ G W} (S T : Subrepresentation σ)
    (φ : (subQuot S T).Equiv τ) (z : G) (c : ℂ) (hz : τ z = c • LinearMap.id) (x : V)
    (hx : x ∈ S.toSubmodule) : σ z x - c • x ∈ T.toSubmodule := by
  let q : S.toSubmodule ⧸ T.toSubmodule.comap S.toSubmodule.subtype := Submodule.Quotient.mk ⟨x, hx⟩
  have h1 := φ.toIntertwiningMap.isIntertwining _ _ z q
  rw [hz] at h1
  have h2 : subQuot S T z q = c • q := by
    apply φ.toLinearEquiv.injective
    refine h1.trans ?_
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact (map_smul φ.toLinearEquiv _ q).symm
  rw [← sub_eq_zero] at h2
  have h3 : subQuot S T z q - c • q =
      Submodule.Quotient.mk (⟨σ z x, S.apply_mem_toSubmodule z hx⟩ - c • ⟨x, hx⟩) := rfl
  rw [h3, Submodule.Quotient.mk_eq_zero] at h2
  exact h2
end GlobalTheory.ScalRight
