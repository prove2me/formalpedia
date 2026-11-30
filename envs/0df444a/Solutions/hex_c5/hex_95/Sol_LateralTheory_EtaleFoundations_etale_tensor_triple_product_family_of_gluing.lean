-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tensor_triple_product_family_of_gluing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:35.589372+00:00
-- url     : https://prove2.me/submissions/5369de72-b4aa-4390-9802-17be448b8504

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_e0.hex_f1.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductFamilyOfGluing
import Theorems.hex_5d.hex_69.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_mraw_nat
import Theorems.hex_87.hex_6c.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_mraw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory.EtaleFoundations.TensTriFamPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hglue : SecGlue) : LateralTheory.EtaleFoundations.EtaleTensorTripleProductFamilyExists := by
  intro R _ I J K T τ hτ M L μ' ν'
  refine ⟨fun U st u w h2 => mfam hglue τ hτ μ' ν' U st u w h2, ?_, ?_⟩
  · intro V U g s t w h a b
    exact mraw_nat hglue τ hτ μ' ν' g a b
  · intro U s t u st tu w h1 h2 h3 h4 a b c
    exact mraw_eq hglue τ hτ μ' ν' U s t u st tu w h1 h2 h3 h4 a b c
end LateralTheory.EtaleFoundations
