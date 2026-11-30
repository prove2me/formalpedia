-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.ann_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:47.007076+00:00
-- url     : https://prove2.me/submissions/c82db95c-eb52-41bf-8060-9cd452dc26ad

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_6b.hex_d9.Thm_CompanionTheory_D_LK_ann_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution {lev : Fin n → ℕ} {x : Cn n V} (hx : SuppIn (inU lev) x) {i : Pos n} (hi : ¬inU lev i) :
    ann i x = 0 := by
  funext A
  by_contra h
  exact hi (hx _ (ann_ne h).2 i (mem_insert_self _ _))
end GlobalTheory.CompanionTheory.GenCOUP
