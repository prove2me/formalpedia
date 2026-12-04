-- Prove2me | Theorems.hex_18.hex_97.Thm_GlobalTheory_HolDict_GelfScalar_trace_map_mul
-- name    : GlobalTheory.HolDict.GelfScalar.trace_map_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:43:09.254175+00:00
-- url     : https://prove2.me/theorems/189793ed-0ccf-55ad-a290-5208cf29548e
-- title:
--   Gelf Scalar: trace map mul
-- statement:
--   The Gelf Scalar construction uses the trace map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandInvariantsActByScalarsHighestWeight.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandInvariantsActByScalarsHighestWeight.lean#L44-L48

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_ef.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsActByScalarsHighestWeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.GelfScalar
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.HolDict.GelfScalar.trace_map_mul (x : Mt n) (M : Matrix (Fin n) (Fin n) A) :
    (x.map (algebraMap ℂ A) * M).trace = (M * x.map (algebraMap ℂ A)).trace := by sorry
