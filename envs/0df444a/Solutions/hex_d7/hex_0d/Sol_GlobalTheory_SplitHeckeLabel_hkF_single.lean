-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.hkF_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:35.578608+00:00
-- url     : https://prove2.me/submissions/1605752c-7869-4163-b0fe-82981154f617

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DoubleCosetOperatorEqLabelOperatorLocalRepsStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitHeckeElementLabelZerosThenNegOnesStatement
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_a4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamilySplitOperatorsEqLabelOperatorsModels
import Theorems.hex_56.hex_67.Thm_GlobalTheory_SplitHeckeLabel_opOf_single
import Theorems.hex_f4.hex_12.Thm_GlobalTheory_SplitHeckeLabel_rightTr_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeLabel
theorem solution {D : D7} (V : HSp D) {W : Type} [AddCommGroup W] [Module ℂ W] (P : Pl D.host.E) (d : List ℤ)
    (F : Bridge.Gf V → W) :
    hkF V P (Finsupp.single d 1) F = opOf (rightTr (finHom V).rangeRestrict W) P (Finsupp.single d 1) F := by
  funext h
  have e1 : hkF V P (Finsupp.single d 1) F h = (1 : ℂ) • ∑ γ ∈ Hk3.rep V P d, F (h * (finHom V).rangeRestrict γ) :=
    Finsupp.sum_single_index (h := fun d (z : ℂ) => z • ∑ γ ∈ Hk3.rep V P d, F (h * (finHom V).rangeRestrict γ))
      (zero_smul ℂ _)
  exact e1.trans ((one_smul ℂ _).trans ((rightTr_sum (finHom V).rangeRestrict _ F h).symm.trans
    (congrArg (fun u : Module.End ℂ (Bridge.Gf V → W) => u F h) (opOf_single _ P d).symm)))
