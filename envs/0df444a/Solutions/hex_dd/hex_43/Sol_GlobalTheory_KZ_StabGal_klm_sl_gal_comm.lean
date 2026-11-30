-- Prove2me | solution 1 for GlobalTheory.KZ.StabGal.klm_sl_gal_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:15:00.410278+00:00
-- url     : https://prove2.me/submissions/d2c6b044-f85b-409d-be69-dca124584fad

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Klm
import Definitions.hex_44.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelElemExponentShimuraStatement
import Definitions.hex_9c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommonLevelSpanMultipleStatement
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabGal
namespace GlobalTheory.KZ.StabGal
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l M : ℕ) [Fact l.Prime] (s : Ω ≃ₐ[ℚ] Ω) (ζ : Ω) (d : ℤ) (γ γ'' : SL(2, ℤ)), 0 < M → IsPrimitiveRoot ζ M → s ζ = ζ ^ d → ((en γ 0 0 : ZMod M) = en γ'' 0 0 ∧ (en γ 0 1 : ZMod M) = d * en γ'' 0 1 ∧ (d : ZMod M) * en γ 1 0 = en γ'' 1 0 ∧ (en γ 1 1 : ZMod M) = en γ'' 1 1) → ∀ y ∈ X.Lev l M, X.klm l (X.sl (ofSL γ)).toRingEquiv (X.klm l (X.gal s) y) = X.klm l (X.gal s) (X.klm l (X.sl (ofSL γ'')).toRingEquiv y) := by
  intro Ω _ _ ε X l M _ s ζ d γ γ'' hM hζ hsd hcong y hy
  refine Submodule.span_induction (p := fun y _ => X.klm l (X.sl (ofSL γ)).toRingEquiv (X.klm l (X.gal s) y) =
      X.klm l (X.gal s) (X.klm l (X.sl (ofSL γ'')).toRingEquiv y)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨f, hf, rfl⟩
    have hr := X.recip M (f : X.K) hM hf ζ hζ s d hsd γ'' γ hcong
    simp only [Tower.klm, LinearMap.baseChange_tmul]
    congr 1
    apply Additive.toMul.injective
    apply Units.ext
    simp [hr]
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro a x _ hx; simp [hx]
end GlobalTheory.KZ.StabGal
