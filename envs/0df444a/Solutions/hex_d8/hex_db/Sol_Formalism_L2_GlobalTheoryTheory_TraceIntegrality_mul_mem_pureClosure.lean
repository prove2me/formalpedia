-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mul_mem_pureClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:38:05.956886+00:00
-- url     : https://prove2.me/submissions/35880f29-d27f-4b5a-847a-51426bf68302

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [CommRing E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {R : Type} [CommRing R] [Algebra F R] (S₁ : Subring E) (S₂ : Subring R)
    {m m' : E ⊗[F] R}
    (hm : m ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r})
    (hm' : m' ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r}) :
    m * m' ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r} := by
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, r, hr, rfl⟩ := hx
    induction hm' using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a', ha', r', hr', rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨a * a', S₁.mul_mem ha ha', r * r', S₂.mul_mem hr hr',
        Algebra.TensorProduct.tmul_mul_tmul _ _ _ _⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg y _ h1 => rw [mul_neg]; exact neg_mem h1
  | zero => rw [zero_mul]; exact zero_mem _
  | add y y' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | neg y _ h1 => rw [neg_mul]; exact neg_mem h1
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
