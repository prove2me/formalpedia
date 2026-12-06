-- Prove2me | solution 1 for GlobalTheory.CuspRep.IsCuspForm.constantTerm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:19:45.525374+00:00
-- url     : https://prove2.me/submissions/751b9c33-16be-4ed4-9a0c-c9a6be8ef84b

import Mathlib
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
import Theorems.hex_b1.hex_a0.Thm_GlobalTheory_CuspRep_IsCuspForm_mem_cuspForms
import Theorems.hex_1a.hex_1a.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_cuspForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep
namespace IsCuspForm
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (φ : Sm E a) (h : IsCuspForm φ) : AutomorphicForm.IsCuspidal (K := E) (n := a) φ.1 :=
  h.mem_cuspForms.2
end IsCuspForm
end GlobalTheory.CuspRep
