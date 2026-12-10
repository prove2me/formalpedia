-- Prove2me | solution 1 for GlobalTheory.UpperShift.quotT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:18:52.58717+00:00
-- url     : https://prove2.me/submissions/4540e62a-f749-4807-8936-9a7853b6d5e7

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormQuotientThetaFlatAttainsSupOffCommonZeros
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZeros
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLe
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_08.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_pointwiseNorm_invariance_holds
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.QuotientMax GlobalTheory.QuotNoMax
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
noncomputable section
open GlobalTheory GlobalTheory.UpperShift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (T : ℕ) (f : Frame X.Ψ r → ℂ)
namespace GlobalTheory.UpperShift
theorem _root_.solution (hf : X.IsSec (Xa.Fp + T • Xa.L) f) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    quotT X Xa Fl T f (lact γ (rmul x b)) = quotT X Xa Fl T f x := by
  unfold quotT thetaFac sumSq
  rw [pointwiseNorm_invariance_holds r X _ _ Xa.et_sec γ hγ x hx b hb, pointwiseNorm_invariance_holds r X _ _ hf γ hγ x hx b hb,
    pointwiseNorm_invariance_holds r X _ _ Xa.firstTheta_vanishes.1.1.1 γ hγ x hx b hb,
    pointwiseNorm_invariance_holds r X _ _ Xa.secondTheta_vanishes.1.1.1 γ hγ x hx b hb]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pointwiseNorm_invariance_holds r X _ _ (Fl.s_van k).1.1.1 γ hγ x hx b hb]
end GlobalTheory.UpperShift
