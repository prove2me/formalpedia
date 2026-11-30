-- Prove2me | Theorems.hex_3e.hex_37.Thm_GlobalTheory_CompanionTheory_GenCOUP_evLc_facts
-- name    : GlobalTheory.CompanionTheory.GenCOUP.evLc_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:11.56525+00:00
-- url     : https://prove2.me/theorems/3e370d3d-bbbd-560b-a5de-5c64faf9bd01
-- title:
--   Gen COUP: ev Lc facts
-- statement:
--   The Gen COUP construction uses the ev Lc facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L856-L883
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L856-L883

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

theorem GlobalTheory.CompanionTheory.GenCOUP.evLc_facts {lev : Fin n → ℕ} (hlev : Monotone lev) {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E)
    (b : FreeAlgebra ℂ (Fin n × Fin n)) :
    ∀ x : Cn n V, SuppIn (inU lev) x → SuppIn (inU lev) (evLc lev E b x) ∧
      (∀ j, CompanionTheory.RgExh.U.Deg j x → CompanionTheory.RgExh.U.Deg j (evLc lev E b x)) ∧
      bd (allT n) E (evLc lev E b x) = evLc lev E b (bd (allT n) E x) := by sorry
