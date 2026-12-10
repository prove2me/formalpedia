-- Prove2me | Theorems.hex_46.hex_1d.Thm_GlobalTheory_AscFlatEquiFB_simpleSum_eq_upSum
-- name    : GlobalTheory.AscFlatEquiFB.simpleSum_eq_upSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:38:16.690117+00:00
-- url     : https://prove2.me/theorems/461d0e08-f9f3-5fbf-bcc1-7e569fe601f4
-- title:
--   Asc Flat Equi FB: simple Sum eq up Sum
-- statement:
--   The Asc Flat Equi FB construction uses the simple Sum eq up Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiToBesselFlatMapEquivariant.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiToBesselFlatMapEquivariant.lean#L62-L74

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleMixedModelValueAtZeroEquivariant
import Definitions.hex_de.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatIntertwinesWeilAction
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSchwartzTargetUnipotentConjBesselCharacter
import Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalOrbitPointEqBesselBasePoint
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreOfExists
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_aa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselFlatMapEquivariant
import Theorems.hex_74.hex_84.Thm_GlobalTheory_Unf_FB_UniRad_simpleSum_eq_upSum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.AscFlatEquiFB
variable {D : D7} {σ : ℕ}

theorem GlobalTheory.AscFlatEquiFB.simpleSum_eq_upSum (B : BesL D σ) {n : GA D B.V} {U : Mx D (σ + 1) (σ + 1)} (e : mt B.V n ⬝ bx B = bx B ⬝ U) :
    simpleSum B.d (vecB B.o B.ζ) n = upSum U := by sorry
