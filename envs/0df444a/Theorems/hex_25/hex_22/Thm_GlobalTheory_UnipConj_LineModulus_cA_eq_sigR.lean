-- Prove2me | Theorems.hex_25.hex_22.Thm_GlobalTheory_UnipConj_LineModulus_cA_eq_sigR
-- name    : GlobalTheory.UnipConj.LineModulus.cA_eq_sigR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:18:37.238357+00:00
-- url     : https://prove2.me/theorems/25224de1-11eb-5e7f-b965-b05b5b1a26c5
-- title:
--   Line Modulus: c A eq sig R
-- statement:
--   The Line Modulus construction uses the c A eq sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLineMeasureScaling.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImaginaryLineMeasureScaling.lean#L52-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharEqAddEquivAddHaarChar
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_08.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLineMeasureScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipConj GlobalTheory.UnipConj.LineModulus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipConj.LineModulus.cA_eq_sigR (σ : E →ₐ[F] E) (x : AE F E) : cA σ x = sigR (AF F) σ x := by sorry
