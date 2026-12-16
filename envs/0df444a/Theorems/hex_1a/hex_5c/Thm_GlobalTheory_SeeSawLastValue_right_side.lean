-- Prove2me | Theorems.hex_1a.hex_5c.Thm_GlobalTheory_SeeSawLastValue_right_side
-- name    : GlobalTheory.SeeSawLastValue.right_side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:06:07.113489+00:00
-- url     : https://prove2.me/theorems/1a5c5844-a1a5-56f4-952e-8625884d5833
-- title:
--   See Saw Last Value: right side
-- statement:
--   The See Saw Last Value construction uses the right side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L249-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L249-L319

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_9e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodLinearAndTranslationCombination
import Definitions.hex_17.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFlatMapIndepUnfoldingStep
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_1a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContractionStatement
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedDataEqKernelDataAtLevel
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegralStatement
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Theorems.hex_0f.hex_b5.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_two
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_ed.hex_e5.Thm_GlobalTheory_RatTrace_right_side
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSawLastValue
open GlobalTheory.SeeSawRhs
variable {D : D7} {c : Comm D} {v : VCom c} {t : Tup c} {w : VTup t}

theorem GlobalTheory.SeeSawLastValue.right_side (hc : c.Is) (hv : v.Is) (ht : t.Is) (hF : VForm v w) (hW : WeilOK (t := t) v) (hG : GValue (t := t) v)
    (hV : VacLaw (t := t) v) (hT : TLaw v w) (hFl : FlatLaw D) (hB : BiAct D) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) {Ψ₁ Ψ₂}
    (h₁ : Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (fun _ => True) Ψ₁) (h₂ : Vac c.ψ _ _ (v.N (j + 1)) v.NT (fun _ => True) Ψ₂)
    (φ : t.Ch j → GA D (c.X j) → ℂ) (hφ : ∀ α, φ α ∈ v.RamAd j) (f : GA D c.T → ℂ) (hf : IsContAut c.T f)
    (hs : ∀ κ, InK c.T v.NT (· ∈ v.tP) κ → rTrans κ f = f) (β : t.Ch (j + 1 + 1)) :
    ∫ h' in c.volT.𝓕, f h' * (∑ α, ∑ γ, c.bl j (t.kom j) (t.kom (j + 1)) (φ α)
        (biComb c.ψ _ _ _ (w.dQ j α γ) (w.dQ (j + 1) γ β) (c.lst j h (v.τ j h) (t.sBF j 0 h)
          (comb c.ψ _ _ (v.eG j) Ψ₁) (comb c.ψ _ _ (v.eGT j h) Ψ₂)))) ((c.oT (j + 1 + 1) h).emb (h', 1)) ∂c.volT.μ =
      v.cG j * w.cT j * ∫ h' in c.volT.𝓕, f h' * t.two j (fun α => v.Sad j (φ α))
        ((v.op j).app c.ψ (c.lst j h (v.τ j h) (t.sBF j 0 h) Ψ₁ Ψ₂)) β ((c.oT (j + 1 + 1) h).emb (h', 1)) ∂c.volT.μ := by sorry
