-- Prove2me | solution 2 for GlobalTheory.KFixIrr.evenStep_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:48:02.139129+00:00
-- url     : https://prove2.me/submissions/3cb48f9f-8879-4838-9f6f-62b801ca8255

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_30.hex_41.Thm_GlobalTheory_KFixIrr_EvenStepTens_pure
import Theorems.hex_9c.hex_7f.Thm_GlobalTheory_KFixIrr_EvenStepTens_witness
import Theorems.hex_8b.hex_8e.Thm_GlobalTheory_KFixIrr_mem_span_tprod_chiOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr
namespace GlobalTheory.KFixIrr
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P Q R S : ℕ) (c : ι → ℚ) (m : ℕ)
    (T₀ T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S), T₀ ≠ 0 →
    T₀ ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S m →
    T ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S (m + 2) →
    T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S (m + 1) ⊔ Submodule.span ℂ {T' | ∃ (w : ι) (Z : Formalism.BasicNotions.TH.Mat R S),
      ∃ T₁ ∈ GlobalTheory.KFixIrr.chiPart ι P Q R S c ⊓ GlobalTheory.KFixIrr.degLE ι P Q R S m,
        T' = GlobalTheory.RealLift.atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (Formalism.BasicNotions.TH.fockAct2 P Q R S Z) T₁} := by
  intro ι _ _ P Q R S c m T₀ T h0 hT₀ hT
  obtain ⟨d, hd, g₀, hg₀⟩ := EvenStepTens.witness c m T₀ h0 hT₀
  have hspan := mem_span_tprod_chiOne ι P Q R S c (m + 2) T hT
  refine (Submodule.span_le.2 ?_ : _ ≤ EvenStepTens.tgt ι P Q R S c m) hspan
  rintro _ ⟨g, hg, hgd, rfl⟩
  exact EvenStepTens.pure c m d hd g₀ hg₀ g hg hgd
end GlobalTheory.KFixIrr
