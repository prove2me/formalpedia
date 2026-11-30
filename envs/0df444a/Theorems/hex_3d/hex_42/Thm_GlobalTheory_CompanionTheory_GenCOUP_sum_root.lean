-- Prove2me | Theorems.hex_3d.hex_42.Thm_GlobalTheory_CompanionTheory_GenCOUP_sum_root
-- name    : GlobalTheory.CompanionTheory.GenCOUP.sum_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:10.9472+00:00
-- url     : https://prove2.me/theorems/3d425646-22a8-5066-a6eb-89af684dabfa
-- title:
--   Gen COUP: sum root
-- statement:
--   The Gen COUP construction uses the sum root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L569-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L569-L578

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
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

theorem GlobalTheory.CompanionTheory.GenCOUP.sum_root {M : Type} [AddCommMonoid M] (f : Pos n → M) (P : Prop) [Decidable P] (x y : Fin n)
    (h : P → x < y) :
    ∑ j : Pos n, (if P ∧ j.1 = (x, y) then f j else 0) = if hP : P then f ⟨(x, y), h hP⟩ else 0 := by sorry
