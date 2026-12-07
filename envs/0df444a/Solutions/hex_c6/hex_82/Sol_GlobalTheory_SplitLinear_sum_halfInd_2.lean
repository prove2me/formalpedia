-- Prove2me | solution 2 for GlobalTheory.SplitLinear.sum_halfInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:20.145451+00:00
-- url     : https://prove2.me/submissions/1be844d1-d09a-4317-9cd4-20b8b77f198a

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_ee.hex_61.Thm_P2M_GlobalTheory_SplitLinear_isHalf_smul__c829f634f915
import Theorems.hex_ef.hex_21.Thm_GlobalTheory_SplitLinear_add_mem_parts
import Theorems.hex_b2.hex_2d.Thm_GlobalTheory_SplitLinear_act_mem_parts
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_SplitLinear_sum_ite_reps
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution {Λ : AddSubgroup (WO S T)} {a e : AE D} (he : e * e = e) (hc : a * cA D a = 0) (hae : a * e = e)
    (h1 : ∀ u ∈ Λ, e • u ∈ Λ) {g : GA D S} {h : GA D T} (hg : SuppAt e S g) (hh : SuppAt e T h) {R : Finset (WO S T)}
    (hR : ∀ u ∈ R, actO S T g h u ∈ Λ ∧ IsHalf e u)
    (hRu : ∀ w, actO S T g h w ∈ Λ → IsHalf e w → ∃! v, v ∈ R ∧ w - v ∈ Λ)
    (hle : ∀ w ∈ Λ, IsHalf e w → actO S T g h w ∈ Λ) :
    ∑ u ∈ R, (fun t => halfInd a Λ (t + u)) = fun t => halfInd a Λ (actO S T g h t) := by
  funext t
  rw [Finset.sum_apply]
  unfold halfInd
  classical
  exact sum_ite_reps (X := half S T e) (actAdd S T g h) (fun u hu => ⟨(hR u hu).1, (isHalf_iff S T).1 (hR u hu).2⟩)
    (fun w hw hw' => hRu w hw ((isHalf_iff S T).2 hw')) (fun w hw hw' => hle w hw ((isHalf_iff S T).2 hw'))
    ((isHalf_iff S T).1 (isHalf_smul' he t)) _ (fun u => t + u ∈ Λ ∧ IsHalf a (t + u)) _
    (fun u hu => add_mem_parts hae h1 t (hR u hu).2) (act_mem_parts hc hae h1 hg hh t)
end GlobalTheory.SplitLinear
