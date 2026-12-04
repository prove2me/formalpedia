-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_primitive_annihilator__329962114937
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:25.527223+00:00
-- url     : https://prove2.me/submissions/327a74fb-aa12-42e2-a0e8-1df394f79b42

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator
import Mathlib
import Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilatorStatement
import Theorems.hex_92.hex_6c.Thm_GlobalTheory_PrimAnnih_exists_primitive_annihilator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (W Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : W →+* Ω), Function.Injective f → ∀ (n : ℕ) (M : 𝓞 F →+* Matrix (Fin n) (Fin n) W) (σ : 𝓞 F →+* Ω), (∀ c : Fin n → Ω, (∀ a, ((M a).map f).mulVec c = σ a • c) → c = 0) → ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι ℤ (𝓞 F)), ∃ w : ι → W, (∃ i, IsUnit (w i)) ∧ ∑ i, w i • M (b i) = 0 := by
  first | exact @GlobalTheory.PrimAnnih.exists_primitive_annihilator | exact GlobalTheory.PrimAnnih.exists_primitive_annihilator | (intros; apply GlobalTheory.PrimAnnih.exists_primitive_annihilator <;> assumption)
end _root_.GlobalTheory.T
