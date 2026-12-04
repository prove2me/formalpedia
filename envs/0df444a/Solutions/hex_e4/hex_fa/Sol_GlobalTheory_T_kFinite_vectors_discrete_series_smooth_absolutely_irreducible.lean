-- Prove2me | solution 1 for GlobalTheory.T.kFinite_vectors_discrete_series_smooth_absolutely_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:46:29.256563+00:00
-- url     : https://prove2.me/submissions/703fc874-03e4-4076-9fce-406cc8de4ed5

import Mathlib
import Definitions.hex_59.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrre
import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsIrrOfEquiv
import Definitions.hex_85.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsKActOfStable
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrreStatement
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_43.hex_59.Thm_GlobalTheory_KFinLoc_kFin_smooth_absIrr
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau), GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin M τ ≤ M.sm τ ∧ ∃ a : Matrix (Fin V.rank) (Fin V.rank) ℂ → Module.End ℂ (GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin M τ), GlobalTheory.Chain.IoLift.IsKAct M τ a ∧ GlobalTheory.Chain.IoLift.AbsIrr (fun X : lieAt V τ => a X) := by
  first | exact @GlobalTheory.KFinLoc.kFin_smooth_absIrr | exact GlobalTheory.KFinLoc.kFin_smooth_absIrr | (intros; apply GlobalTheory.KFinLoc.kFin_smooth_absIrr <;> assumption)
end _root_.GlobalTheory.T
