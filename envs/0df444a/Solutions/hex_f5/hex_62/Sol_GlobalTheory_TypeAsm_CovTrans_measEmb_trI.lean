-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CovTrans.measEmb_trI
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:57.065902+00:00
-- url     : https://prove2.me/submissions/1c2e4266-8989-4a29-8243-c3379a0d9deb

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_TypeAsm_CovTrans_back_trI
import Theorems.hex_10.hex_4d.Thm_GlobalTheory_TypeAsm_CovTrans_measurableSet_Sg
import Theorems.hex_24.hex_d4.Thm_GlobalTheory_TypeAsm_CovTrans_measurable_back
import Theorems.hex_df.hex_b3.Thm_GlobalTheory_TypeAsm_CovTrans_measurable_trI
import Theorems.hex_17.hex_31.Thm_GlobalTheory_TypeAsm_CovTrans_range_trI
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
theorem solution : MeasurableEmbedding (trI C) := by
  exact MeasurableEmbedding.of_measurable_inverse (measurable_trI C) (by rw [range_trI]; exact measurableSet_Sg C)
    (measurable_back C) (back_trI C)
