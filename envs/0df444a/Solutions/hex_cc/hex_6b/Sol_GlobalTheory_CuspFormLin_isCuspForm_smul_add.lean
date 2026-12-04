-- Prove2me | solution 1 for GlobalTheory.CuspFormLin.isCuspForm_smul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:16.150303+00:00
-- url     : https://prove2.me/submissions/6a415dd2-7739-4976-bca3-36b818d60d7b

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
import Theorems.hex_4a.hex_b8.Thm_GlobalTheory_CuspFormLin_isAutForm_smul_add
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspFormLin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {d : ℕ}
namespace GlobalTheory.CuspFormLin
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (d : ℕ) (c : ℂ)
    (φ ψ : Sm E d) (h : IsCuspForm φ) (h' : IsCuspForm ψ) : IsCuspForm (c • φ + ψ) := by
  refine ⟨isAutForm_smul_add c h.1 h'.1, fun r h0 h1 _ _ ν 𝓕 hν h𝓕 g => ?_⟩
  have i := CuspidalL2GL.integrableOn_unip (ContAut.continuous_of_isOpen_stab E d φ h.1.level) h.1.left ν h𝓕 g
  have i' := CuspidalL2GL.integrableOn_unip (ContAut.continuous_of_isOpen_stab E d ψ h'.1.level) h'.1.left ν h𝓕 g
  change ∫ x in 𝓕, (c * φ.1 (unip x * g) + ψ.1 (unip x * g)) ∂ν = 0
  rw [integral_add (i.const_mul c) i', integral_const_mul, h.2 r h0 h1 ν 𝓕 hν h𝓕 g, h'.2 r h0 h1 ν 𝓕 hν h𝓕 g,
    mul_zero, add_zero]
end GlobalTheory.CuspFormLin
