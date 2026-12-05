-- Prove2me | solution 1 for GlobalTheory.T.latticeLevel_eq_unitary_inf_frame_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:30:39.281299+00:00
-- url     : https://prove2.me/submissions/8b9d4086-37e1-4ea9-8b39-a7ffad8fd713

import Mathlib
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeLevelEqUnitaryInfFrameStabilizer
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeLevelEqUnitaryInfFrameStabilizerStatement
import Theorems.hex_ce.hex_f7.Thm_GlobalTheory_LatLevEq_latLev_eq_UA_inf_St

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)), Formalism.IndefR.Lev.IsBaseFrame V β Λ 1 → GlobalTheory.Mass.Levels.latLev V = Formalism.L2.DIV.UA D.sp.cm V.gram ⊓ Formalism.L2.DIV.St β := by
  first | exact @GlobalTheory.LatLevEq.latLev_eq_UA_inf_St | exact GlobalTheory.LatLevEq.latLev_eq_UA_inf_St | (intros; apply GlobalTheory.LatLevEq.latLev_eq_UA_inf_St <;> assumption)
