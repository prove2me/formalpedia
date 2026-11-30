-- Prove2me | solution 1 for GlobalTheory.Parabolic.HasCuspSupport.of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:21.805874+00:00
-- url     : https://prove2.me/submissions/25fea0b0-4cae-4d49-8355-95a2c1df4d0b

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV GlobalTheory.FiniteGL GlobalTheory.PRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.Parabolic
variable {k : Type} [Field k] {N : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.Parabolic
namespace HasCuspSupport
theorem _root_.solution {κ : Representation ℂ (GL (Fin N) k) V} {κ' : Representation ℂ (GL (Fin N) k) W}
    {s : Multiset (GradedClass k)} (h : HasCuspSupport κ s) (e : κ.Equiv κ') : HasCuspSupport κ' s := by
  obtain ⟨hκ, h, d, hd, Y, _, _, _, ρ, hpos, hi, hc, he, rfl⟩ := h
  exact ⟨isIrreducible_of_equiv e hκ, h, d, hd, Y, _, _, _, ρ, hpos, hi, hc, (Embeds.of_equiv e.symm).trans he, rfl⟩
end HasCuspSupport
end GlobalTheory.Parabolic
