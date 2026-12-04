-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.exists_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:29.549478+00:00
-- url     : https://prove2.me/submissions/b81d1a65-0be3-4cd0-adba-59f6e964649c

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_70.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Hcptgen
import Definitions.hex_87.hex_cd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLev
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Definitions.hex_e1.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Famproj
import Theorems.hex_11.hex_89.Thm_PositivityTheory_HtPt_Famproj_rt_sq_map
import Theorems.hex_e4.hex_9b.Thm_PositivityTheory_HtPt_Famproj_bar_rt
import Theorems.hex_4e.hex_06.Thm_PositivityTheory_HtPt_Famproj_bar_bar
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_41.hex_d0.Thm_PositivityTheory_HtPt_Famproj_exists_emb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution {l : Level H} (c : Coeff l) {Ω : Type} [Field Ω] (j : c.F →+* Ω) (σ : E →+* Ω) :
    ∃ s, ∀ a : 𝓞 E, j (labelEmb c s (H.bar a)) = σ a := by
  obtain ⟨τ, rfl⟩ := exists_emb E c.F c.conj j σ
  have h3 : τ H.rt ^ 2 = H.rt0 ^ 2 := by rw [H.sqrt_neg_disc_sq, rt_sq_map]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
  · refine ⟨.inr ⟨τ, h⟩, fun a => ?_⟩
    change j (τ.codRestrict c.F (c.conj τ) (H.bar (H.bar a) : 𝓞 E)) = _
    rw [bar_bar]; rfl
  · refine ⟨.inl ⟨τ.comp (IsCMField.complexConj E).toRingEquiv.toRingHom, ?_⟩, fun a => ?_⟩
    · change τ (IsCMField.complexConj E H.rt) = _
      rw [← H.bar_eq, bar_rt]; simp [h]
    · refine congrArg j (Subtype.ext ?_)
      change τ (IsCMField.complexConj E (H.bar a : 𝓞 E)) = τ a
      rw [← H.bar_eq, bar_bar]
end PositivityTheory.HtPt.Famproj
