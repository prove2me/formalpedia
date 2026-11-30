-- Prove2me | solution 1 for GlobalTheory.KZ.GalCont.kmap_sub_mem_of_ASet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:12:04.500583+00:00
-- url     : https://prove2.me/submissions/873b7227-b87c-43aa-8527-03d2936992a8

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Theorems.hex_23.hex_0b.Thm_GlobalTheory_KZ_GalCont_fix_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.GalCont
theorem _root_.solution (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (a : X.Khat l) (ha : a ∈ X.ASet l)
    (n : ℕ) : ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) →
      X.kmap l (X.gal s) a - a ∈ (idl l) ^ n • (⊤ : Submodule ℤ_[l] (X.Khat l)) := by
  obtain ⟨f, -, hf⟩ := ha n
  obtain ⟨E, hE⟩ := fix_fin X (f : X.K)
  refine ⟨E, fun s hs => ?_⟩
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
    map_sub, sub_eq_zero]
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply]
  change (AdicCompletion.map _ _ a).val n = a.val n
  rw [AdicCompletion.map_val_apply, ← AdicCompletion.eval_apply, hf]
  rw [Tower.cls, LinearMap.reduceModIdeal_apply, LinearMap.baseChange_tmul]
  have hu : Units.map (X.gal s).toMonoidHom f = f := Units.ext (hE s hs)
  congr 2
end GlobalTheory.KZ.GalCont
