-- Prove2me | solution 2 for GlobalTheory.AdTh.MinorWeight.pure_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:52.695969+00:00
-- url     : https://prove2.me/submissions/313a28cf-6c0c-4b40-b8a3-95a4ea44f6f7

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_e4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftInfinityTypesAtRealPlace
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilMaximalCompactFockSubstitutionCharacterStatement
import Definitions.hex_04.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeCoefficientWeightEqMinorWeightsStatement
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_9e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorTorusAction
import Theorems.hex_58.hex_cb.Thm_GlobalTheory_FockIndep_pure_one
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_Ker_FockAlg_pure_one
import Theorems.hex_50.hex_47.Thm_GlobalTheory_AdTh_VecFock_pureTensorL_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MinorWeight
open GlobalTheory.JointHarm
theorem _root_.solution {ι X : Type} (A : ι → (X → ℂ) → (X → ℂ)) (f : X → ℂ) : pureTensorL A f 1 = f := by
  first
  | exact (GlobalTheory.AdTh.VecFock.pureTensorL_one A f)
  | (intros; exact (GlobalTheory.AdTh.VecFock.pureTensorL_one A f))
  | (apply GlobalTheory.AdTh.VecFock.pureTensorL_one <;> first | assumption | infer_instance)
