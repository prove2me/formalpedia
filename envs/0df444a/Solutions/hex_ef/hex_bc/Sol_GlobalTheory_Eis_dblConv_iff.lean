-- Prove2me | solution 1 for GlobalTheory.Eis.dblConv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:24:34.803152+00:00
-- url     : https://prove2.me/submissions/6ec459a0-47fd-43b8-b115-559796542a04

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_7a.hex_74.Thm_GlobalTheory_Eis_dblIntegrandQ_mk
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_Eis_DblConv_dblInt_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {m : Measure (GA D V)} {E E' : GA D (dblSp V) → ℂ} {f₁ f₂ f : GA D V → ℂ} {𝓕 : Set (GA D V)}
variable [SigmaFinite m]
variable [m.IsMulLeftInvariant]
namespace GlobalTheory.Eis
theorem _root_.solution (hi : LeftInv ((GQ V).prod (GQ V)) (dblIntegrand V μ E f₁ f₂))
    (hm : Measurable (dblIntegrand V μ E f₁ f₂)) (h : IsFundamentalDomain (GQ V) 𝓕 m) :
    DblConv V μ m E f₁ f₂ ↔ IntegrableOn (dblIntegrand V μ E f₁ f₂) (𝓕 ×ˢ 𝓕) (m.prod m) := by
  refine ⟨fun hc => (hc.dblInt_eq h).1, fun hc => ⟨hi, ?_⟩⟩
  have e : dblIntegrandQ V μ E f₁ f₂ ∘ Prod.map (mk (GQ V)) (mk (GQ V)) = dblIntegrand V μ E f₁ f₂ :=
    funext fun g => dblIntegrandQ_mk hi g.1 g.2
  have e' : dblIntegrandQ V μ E f₁ f₂ = dblIntegrand V μ E f₁ f₂ ∘ Prod.map (sec (GQ V)) (sec (GQ V)) :=
    funext fun q => (congrArg _ (Prod.ext (mk_sec q.1) (mk_sec q.2)).symm).trans (dblIntegrandQ_mk hi _ _)
  rw [IntegrableOn, ← Measure.prod_restrict, ← e] at hc
  exact (((measurePreserving_mk h).prod (measurePreserving_mk h)).integrable_comp (e' ▸ (hm.comp
    (measurableEmbedding_sec.measurable.prodMap measurableEmbedding_sec.measurable)).aestronglyMeasurable)).1 hc
end GlobalTheory.Eis
