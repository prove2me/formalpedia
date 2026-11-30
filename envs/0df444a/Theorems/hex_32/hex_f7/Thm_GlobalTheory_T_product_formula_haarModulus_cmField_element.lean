-- Prove2me | Theorems.hex_32.hex_f7.Thm_GlobalTheory_T_product_formula_haarModulus_cmField_element
-- name    : GlobalTheory.T.product_formula_haarModulus_cmField_element
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:20:14.802429+00:00
-- url     : https://prove2.me/theorems/32f7a244-5045-5cf6-a5e5-a3c7166da4de
-- title:
--   T: product formula haar Modulus cm Field element
-- statement:
--   The T construction uses the product formula haar Modulus cm Field element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProductFormulaHaarModulusCmFieldElementStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProductFormulaHaarModulusCmFieldElementStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElement
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.product_formula_haarModulus_cmField_element : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ u : E, u ≠ 0 → (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => modu (Fv F v ⊗[F] E) (inclR (Fv F v) u)).Finite ∧ modu (Ainf F ⊗[F] E) (inclR (Ainf F) u) * ∏ᶠ v : HeightOneSpectrum (𝓞 F), modu (Fv F v ⊗[F] E) (inclR (Fv F v) u) = 1 := by sorry
