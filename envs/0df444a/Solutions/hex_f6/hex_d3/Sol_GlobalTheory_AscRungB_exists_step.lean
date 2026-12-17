-- Prove2me | solution 1 for GlobalTheory.AscRungB.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:10:33.467699+00:00
-- url     : https://prove2.me/submissions/4405bfb4-bb74-496c-a18e-3185f1fe134e

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreOfExists
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_8a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridConjugationWeilDataInverseCharacterStatement
import Definitions.hex_fd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineVectorsInvertibleOnThetaFunctionsStatement
import Definitions.hex_01.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftPeriodsIsTameThetaFunctionalStatement
import Definitions.hex_36.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLiftStatement
import Definitions.hex_5f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselNonvanishingTower
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_Unf_Inhab_nonempty_volU
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_Unf_VolExist_nonempty_volM
import Theorems.hex_eb.hex_2e.Thm_GlobalTheory_Unf_VolExist_nonempty_volU
import Theorems.hex_89.hex_4d.Thm_GlobalTheory_Unf_descent_of_weilDatumExists
import Theorems.hex_9a.hex_38.Thm_GlobalTheory_WeilDatumExistence_weilDatumExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.AscRungB
namespace GlobalTheory.AscRungB
theorem _root_.solution {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ)
    {χV χW : (AE D)ˣ →* Circle} {om : Om V W} (h : IsWeilDatumO ψ V W χV χW om) (vW : GlobalTheory.Unf.Vol W) :
    ∃ s : Step ψ V V₀ W W₀ ρ σ, s.χV = χV ∧ s.χW = χW ∧ s.om = om ∧ s.vW = vW := by
  have hDesc := GlobalTheory.Unf.descent_of_weilDatumExists D (GlobalTheory.WeilDatumExistence.weilDatumExists D)
  obtain ⟨om₁, h₁⟩ := (hDesc ψ V W χV χW om h).1 V₀ ρ dV
  obtain ⟨om₀, h₀⟩ := (hDesc ψ V₀ W χV χW om₁ h₁).2 W₀ σ dW
  obtain ⟨vS⟩ := GlobalTheory.Unf.VolExist.nonempty_volM D W.rank ρ
  obtain ⟨vT⟩ := GlobalTheory.Unf.VolExist.nonempty_volM D σ V₀.rank
  obtain ⟨vU⟩ := GlobalTheory.Unf.VolExist.nonempty_volU D ρ
  exact ⟨⟨χV, χW, om, om₀, h, h₀, vW, vS, vT, vU⟩, rfl, rfl, rfl, rfl⟩
end GlobalTheory.AscRungB
