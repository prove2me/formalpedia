-- Prove2me | Theorems.hex_1d.hex_04.Thm_P2M_GlobalTheory_LocBasisInt_norm_le_one_of_isIntegral__f9f2f8306234
-- name    : P2M_GlobalTheory_LocBasisInt_norm_le_one_of_isIntegral__f9f2f8306234
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:50:11.450478+00:00
-- url     : https://prove2.me/theorems/1d045ac6-3fdc-530b-9b61-a55ded234ab2
-- title:
--   P2 M Global Theory Loc Basis Int norm le one of is Integral  f9f2f8306234: P2 M Global Theory Loc Basis Int norm le one of is Integral  f9f2f8306234
-- statement:
--   The P2 M Global Theory Loc Basis Int norm le one of is Integral  f9f2f8306234 construction uses the P2 M Global Theory Loc Basis Int norm le one of is Integral  f9f2f8306234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisIntegralRelativeAdelicPoint.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisIntegralRelativeAdelicPoint.lean#L23-L27

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_63.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalBasisIntegralRelativeAdelicPoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBasisInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_LocBasisInt_norm_le_one_of_isIntegral__f9f2f8306234 {K : Type} [NormedField K] [IsUltrametricDist K] {x : K} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by sorry

alias «GlobalTheory».«LocBasisInt».«norm_le_one_of_isIntegral'» := P2M_GlobalTheory_LocBasisInt_norm_le_one_of_isIntegral__f9f2f8306234
