-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tensInt_le_pureClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:02.215161+00:00
-- url     : https://prove2.me/submissions/a5942876-2726-4390-976b-c3ab185de4e3

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_d8.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mul_mem_pureClosure
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
    {z : E ⊗[F] R} (hz : z ∈ tensInt (F := F) R S₁ S₂) :
    z ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r} := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨r, rfl⟩
    · exact AddSubgroup.subset_closure ⟨a, a.2, 1, S₂.one_mem, rfl⟩
    · exact AddSubgroup.subset_closure ⟨1, S₁.one_mem, r, r.2, rfl⟩
  | zero => exact zero_mem _
  | one => exact AddSubgroup.subset_closure ⟨1, S₁.one_mem, 1, S₂.one_mem, rfl⟩
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | neg x _ h1 => exact neg_mem h1
  | mul x y _ _ h1 h2 => exact mul_mem_pureClosure S₁ S₂ h1 h2
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
