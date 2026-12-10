-- Prove2me | solution 1 for GlobalTheory.AvgLevel.avg_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:49:58.586972+00:00
-- url     : https://prove2.me/submissions/5548ce3b-0c15-4e55-85aa-8195d76a4167

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLiftsStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialTwistBaseLevelEqTupleParahoricStatement
import Definitions.hex_a5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelLiftBaseOfRealisationLiftStatement
import Definitions.hex_86.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedLiftUnipotentTypeBaseLevelForm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AvgLevel
open Formalism.IndefR.Lev
namespace GlobalTheory.AvgLevel
theorem _root_.solution {G : Type} [Fintype G] (inU : G → Prop) [DecidablePred inU] (Λ lc ev : G → ℂ) (F : ℂ)
    (hlc : ∀ g, lc g ≠ 0) (hev : ∀ g, inU g → Λ g = lc g * ev g) (hev0 : ∀ g, inU g → ev g ≠ 0)
    (hN : ((Finset.univ.filter inU).card : ℂ) ≠ 0) :
    ∑ g, (if inU g then ((Finset.univ.filter inU).card : ℂ)⁻¹ * (Λ g)⁻¹ * lc g else 0) * (ev g * F) = F := by
  have e : ∀ g, (if inU g then ((Finset.univ.filter inU).card : ℂ)⁻¹ * (Λ g)⁻¹ * lc g else 0) * (ev g * F) =
      if inU g then ((Finset.univ.filter inU).card : ℂ)⁻¹ * F else 0 := by
    intro g
    by_cases hg : inU g
    · rw [if_pos hg, if_pos hg, hev g hg]
      field_simp [hlc g, hev0 g hg]
    · rw [if_neg hg, if_neg hg, zero_mul]
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp
end GlobalTheory.AvgLevel
