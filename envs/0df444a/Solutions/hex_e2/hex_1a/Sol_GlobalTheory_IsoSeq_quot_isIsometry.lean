-- Prove2me | solution 1 for GlobalTheory.IsoSeq.quot_isIsometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:05:17.05143+00:00
-- url     : https://prove2.me/submissions/4c6252bd-553f-4971-a0c0-ea094f80c48c

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometry
import Definitions.hex_e5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsoIsometric
import Theorems.hex_fa.hex_47.Thm_GlobalTheory_IsoSeq_mapChart_quot
import Theorems.hex_80.hex_fd.Thm_GlobalTheory_IsoSeq_gram_mapChart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_66.hex_89.Thm_GlobalTheory_Met_ext_of_exists
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoSeq
open GlobalTheory.VBExt (AdaptedChart)
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
  {S S' : ShortComplex X.Modules} {r s : ℕ}
  {e₁ : S.X₁ ≅ S'.X₁} {e₂ : S.X₂ ≅ S'.X₂} {e₃ : S.X₃ ≅ S'.X₃}
  (he : e₁.hom ≫ S'.f = S.f ≫ e₂.hom) (hg : S.g ≫ e₃.hom = e₂.hom ≫ S'.g)
  {h : VMetric p S.X₂ (r + s)} {h' : VMetric p S'.X₂ (r + s)}
include he hg
namespace GlobalTheory.IsoSeq
theorem _root_.solution (hS : S.ShortExact) (hS' : S'.ShortExact) (h₁ : IsVB S.X₁ r)
    (h₃ : IsVB S.X₃ s) (h₁' : IsVB S'.X₁ r) (h₃' : IsVB S'.X₃ s) (hI : h.IsIsometry h' e₂) :
    (h.quot hS h₁ h₃).IsIsometry (h'.quot hS' h₁' h₃') e₃ := by
  rw [VMetric.isIsometry_iff]
  refine VMetric.ext (funext fun σ => Met.ext_of_exists fun y => ?_)
  obtain ⟨a, ha⟩ := Met.exists_adapted hS h₁ h₃ y
  refine ⟨(mapChart e₁ e₂ e₃ hg a).quot, ha, ?_⟩
  change ((h'.met σ).quot hS' h₁' h₃').G _ y = (((h.met σ).quot hS h₁ h₃).map e₃).G _ y
  rw [Met.quot_G _ hS' h₁' h₃' (mapChart e₁ e₂ e₃ hg a) ha, mapChart_quot e₁ e₂ e₃ hg,
    Met.map_G _ _ _ ha, Met.quot_G _ hS h₁ h₃ a ha, gram_mapChart he hg hI σ a ha]
end GlobalTheory.IsoSeq
