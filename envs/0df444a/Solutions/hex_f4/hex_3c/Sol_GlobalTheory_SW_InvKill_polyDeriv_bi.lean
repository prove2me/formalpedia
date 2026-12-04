-- Prove2me | solution 1 for GlobalTheory.SW.InvKill.polyDeriv_bi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:16.076152+00:00
-- url     : https://prove2.me/submissions/ca4a38f6-ebde-4d6a-86b2-44384730460a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
import Theorems.hex_72.hex_53.Thm_GlobalTheory_SW_InvKill_smooth
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_SW_InvKill_polyDeriv_aeval_lin
import Theorems.hex_23.hex_ec.Thm_GlobalTheory_SW_InvKill_polyDeriv_mul
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_Jet_polyDeriv_comp_clm
import Theorems.hex_3c.hex_f7.Thm_GlobalTheory_ThFr_differentiable_polyDeriv
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {ι σ W : Type} [Fintype σ] [DecidableEq σ] [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.SW.InvKill
theorem _root_.solution {G : (σ → ℂ) → ℂ} (hG : Differentiable ℂ G) (A B : W →L[ℂ] (σ → ℂ))
    (u : ι → W) (P Q : MvPolynomial ι ℂ) :
    polyDeriv P u (fun z => polyDeriv Q u (fun w => G (A z + B w)) 0) 0 =
      polyDeriv (aeval (fun l => lin (A (u l))) P * aeval (fun l => lin (B (u l))) Q)
        (crdDir σ) G 0 := by
  have h1 (z : W) : polyDeriv Q u (fun w => G (A z + B w)) 0 =
      ((fun y => polyDeriv Q (B ∘ u) G y) ∘ A) z := by
    have h := Jet.polyDeriv_comp_clm Q u (F := fun v => G (A z + v)) (by fun_prop) B 0
    refine h.trans ?_
    simp only [polyDeriv, iteratedFDeriv_comp_add_left, map_zero, add_zero, Function.comp_apply]
  have hd := differentiable_polyDeriv (smooth hG) Q (B ∘ u)
  rw [funext h1, Jet.polyDeriv_comp_clm P u hd, map_zero, polyDeriv_mul hG,
    funext (polyDeriv_aeval_lin hG _ Q)]
  exact (polyDeriv_aeval_lin hd _ P 0).symm
end GlobalTheory.SW.InvKill
