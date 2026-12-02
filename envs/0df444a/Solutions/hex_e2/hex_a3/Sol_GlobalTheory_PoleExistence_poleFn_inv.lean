-- Prove2me | solution 1 for GlobalTheory.PoleExistence.poleFn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:13:15.364446+00:00
-- url     : https://prove2.me/submissions/c2be972d-a21a-4a6b-b98d-d2b1fa7c65f2

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_57.hex_31.Thm_GlobalTheory_PoleExistence_poleFn_eq
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_MajInv_lact_mem_dom
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} {X : Data E r} {G : Subgroup (GL (Fin r) E)} {x0 x : Frame X.Ψ r} {ρ0 : ℝ} {k : ℝ → ℝ}
namespace GlobalTheory.PoleExistence
theorem _root_.solution (hG : FreeBall X G x0 ρ0) {γ : GL (Fin r) E} (hγ : γ ∈ G) (hx : x ∈ X.dom)
    {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    poleFn X G x0 ρ0 k (lact γ (rmul x b)) = poleFn X G x0 ρ0 k x := by
  have e : ∀ g : GL (Fin r) E, rhX X x0 (lact g (lact γ (rmul x b))) = rhX X x0 (lact (g * γ) x) :=
    fun g => by rw [← FundSetPf.lact_mul, FundSetPf.lact_rmul, rhX_rmul _ _ hb]
  by_cases hex : ∃ g, g ∈ G ∧ rhX X x0 (lact g x) < ρ0
  · obtain ⟨g, hg, h⟩ := hex
    have e' := e (g * γ⁻¹)
    rw [inv_mul_cancel_right] at e'
    rw [poleFn_eq hG hx hg h, poleFn_eq hG (MajInv.lact_mem_dom X (hG.isUStab hγ) (OntoS.dom_rmul X hx hb))
      (G.mul_mem hg (G.inv_mem hγ)) (by rwa [e']), e']
  · have hex' : ¬ ∃ g, g ∈ G ∧ rhX X x0 (lact g (lact γ (rmul x b))) < ρ0 := by
      rintro ⟨g, hg, h⟩
      exact hex ⟨g * γ, G.mul_mem hg hγ, by rwa [← e]⟩
    rw [poleFn, poleFn, dif_neg hex, dif_neg hex']
end GlobalTheory.PoleExistence
