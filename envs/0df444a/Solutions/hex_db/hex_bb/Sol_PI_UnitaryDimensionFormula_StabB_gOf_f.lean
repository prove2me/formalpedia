-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.gOf_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:44.889423+00:00
-- url     : https://prove2.me/submissions/d574c6a0-9642-43e8-bbb2-9ce1bf7780c2

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
import Theorems.hex_67.hex_84.Thm_PI_UnitaryDimensionFormula_StabB_gOf_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.StabB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace PI.UnitaryDimensionFormula.StabB
theorem _root_.solution (u : D.what₂.Word) (η : Hfin X u) (hη : η ∈ (iotaF X u).range) (a : Fin D.R.rS) :
    gOf X (matOf X (η : X.B.I.Gf)) (X.fY a) = X.fY a :=
  gOf_fix X u η hη _ (Or.inl (Or.inr ⟨a, rfl⟩))
end PI.UnitaryDimensionFormula.StabB
