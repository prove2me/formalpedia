-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_prod_fundamentalDomain_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:14:00.78673+00:00
-- url     : https://prove2.me/submissions/50a36871-7e1b-49f5-a7ba-2093ccf31ebc

import Mathlib
import Definitions.hex_f8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFundamentalDomainOfExtension
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFundamentalDomainOfExtensionStatement
import Theorems.hex_75.hex_cd.Thm_GlobalTheory_prod_fundamentalDomain_of_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [AddCommGroup V₂] (Λ : AddSubgroup (V₁ × V₂)) (D₁ : Set V₁) (D₂ : Set V₂), (∀ a : V₁, ∃! l, l ∈ {a : V₁ | (a, (0 : V₂)) ∈ Λ} ∧ a + l ∈ D₁) → (∀ b : V₂, ∃! l, l ∈ {b : V₂ | ∃ a : V₁, (a, b) ∈ Λ} ∧ b + l ∈ D₂) → ∀ v : V₁ × V₂, ∃! l, l ∈ Λ ∧ v + l ∈ D₁ ×ˢ D₂ := by
  first | exact @GlobalTheory.prod_fundamentalDomain_of_extension | exact GlobalTheory.prod_fundamentalDomain_of_extension | (intros; apply GlobalTheory.prod_fundamentalDomain_of_extension <;> assumption)
end _root_.GlobalTheory.T
