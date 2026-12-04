-- Prove2me | solution 1 for Formalism.ExponentWindows.E.good_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:23.686297+00:00
-- url     : https://prove2.me/submissions/f9eef37f-bf7a-4646-a9ed-a2d96443b1bd

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_01.hex_a1.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_lattice_exponent_property_mono
import Theorems.hex_0c.hex_97.Thm_Formalism_ExponentWindows_E_lattice_induction_lemma_holds
import Theorems.hex_d0.hex_b5.Thm_Formalism_ExponentWindows_E_lattice_filtration_first_form
import Theorems.hex_01.hex_19.Thm_Formalism_ExponentWindows_E_saturation_holds_alt
import Theorems.hex_94.hex_c4.Thm_Formalism_ExponentWindows_E_gamma_injective_holds
import Theorems.hex_d6.hex_bf.Thm_Formalism_ExponentWindows_E_height_bound_holds
import Theorems.hex_89.hex_86.Thm_Formalism_ExponentWindows_E_second_rule_first_form
import Theorems.hex_b3.hex_82.Thm_Formalism_ExponentWindows_E_lattice_filtration_second_form
import Theorems.hex_9d.hex_7f.Thm_Formalism_ExponentWindows_E_saturation_first_form_holds
import Theorems.hex_50.hex_18.Thm_Formalism_ExponentWindows_E_truncation_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : LatGoodOf := by
  intro O _ _ _ ϖ B u₁ n _ Cu j M g G sig Mi V _ _ L hϖ hd h0 hp hl hj h3 h4u hG hs hP9 hP5 hMi
    hthin hfree hcomp hxreg hlt
  have hF1 := lattice_filtration_first_form O B n M V L Mi h3 hP5 hMi
  have hsat := saturation_first_form_holds O ϖ B j M g hϖ hd h0 h3
  have htr := truncation_holds O B j M g sig hl hj h3 hs
  exact ⟨hP9, hF1.2, lattice_filtration_second_form O B n M V L h3 hF1.1 hcomp hxreg,
    fun c hc => lattice_induction_lemma_holds O B n j M g G V L c (by omega)
      (fun k h1 h2 => lattice_exponent_property_mono L (hP5 _) (hthin c hc k h1 h2)),
    fun c _ => second_rule_first_form O B n j M g sig V L c htr (height_bound_holds O B u₁ n M V L c hp h4u hP9),
    fun c _ => gamma_injective_holds O B u₁ n M V L c h4u hP9,
    fun c hc => saturation_holds_alt O B n j _ V L c hsat (hfree c hc), hlt⟩
end Formalism.ExponentWindows.E
