-- Prove2me | Theorems.hex_04.hex_94.Thm_PI_UnitaryDimensionFormula_StabB_latS_mul
-- name    : PI.UnitaryDimensionFormula.StabB.latS_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:08:32.125017+00:00
-- url     : https://prove2.me/theorems/049479a5-867b-5511-a528-5b0bc3f49d9a
-- title:
--   Stab B: lat S mul
-- statement:
--   The Stab B construction uses the lat S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L141-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L141-L169

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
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

theorem PI.UnitaryDimensionFormula.StabB.latS_mul (u : D.what₂.Word) (η : Hfin X u) (hη : η ∈ (iotaF X u).range) (h : X.B.I.Gf) :
    latS X u ((η : X.B.I.Gf) * h) = gOf X (matOf X (η : X.B.I.Gf)) '' latS X u h := by sorry
