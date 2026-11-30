-- Prove2me | solution 1 for GlobalTheory.K4.exists_isTopLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:34:33.723289+00:00
-- url     : https://prove2.me/submissions/159afd72-6c29-4782-918e-a329534d9da0

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Theorems.hex_50.hex_c0.Thm_GlobalTheory_K4_gal_mul_apply
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_K4_gal_one_apply
import Theorems.hex_64.hex_c8.Thm_GlobalTheory_K4_gal_mem_topL
import Theorems.hex_4f.hex_5e.Thm_GlobalTheory_K4_mem_mdl_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
namespace GlobalTheory.K4
theorem _root_.solution [IsAlgClosed Ω] (X : Tower Ω ε) {M : ℕ} (hM : M ≠ 0) {σ : Ω ≃ₐ[ℚ] Ω} (hσ : σ ∈ fixMu Ω M) :
    ∃ φ, IsTopLift X M σ φ := by
  let e : topL X M ≃+* topL X M :=
    { toFun := fun f => ⟨X.gal σ f, gal_mem_topL X hM hσ f.2⟩
      invFun := fun f => ⟨X.gal σ⁻¹ f, gal_mem_topL X hM (inv_mem hσ) f.2⟩
      left_inv := fun f => Subtype.ext (by
        show X.gal σ⁻¹ (X.gal σ f) = f
        rw [← gal_mul_apply, inv_mul_cancel, gal_one_apply])
      right_inv := fun f => Subtype.ext (by
        show X.gal σ (X.gal σ⁻¹ f) = f
        rw [← gal_mul_apply, mul_inv_cancel, gal_one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul (X.gal σ) (a : X.K) b)
      map_add' := fun a b => Subtype.ext (map_add (X.gal σ) (a : X.K) b) }
  let E : topBar X M ≃+* topBar X M := IsAlgClosure.equivOfEquiv (topBar X M) (topBar X M) e
  have hE : ∀ f : topL X M, E (algebraMap (topL X M) (topBar X M) f) = algebraMap (topL X M) (topBar X M) (e f) :=
    fun f => IsAlgClosure.equivOfEquiv_algebraMap _ _ e f
  refine ⟨AlgEquiv.ofRingEquiv (f := E) fun a => ?_, fun f => ⟨e f, rfl, hE f⟩⟩
  rw [IsScalarTower.algebraMap_apply (topF X M) (topL X M) (topBar X M), hE]
  congr 1
  exact Subtype.ext (((mem_mdl_iff X _ _ _).1 a.2).2 σ hσ)
end GlobalTheory.K4
