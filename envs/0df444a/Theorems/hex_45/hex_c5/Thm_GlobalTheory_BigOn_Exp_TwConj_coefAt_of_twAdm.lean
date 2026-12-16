-- Prove2me | Theorems.hex_45.hex_c5.Thm_GlobalTheory_BigOn_Exp_TwConj_coefAt_of_twAdm
-- name    : GlobalTheory.BigOn.Exp.TwConj.coefAt_of_twAdm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:26:52.739986+00:00
-- url     : https://prove2.me/theorems/45c55ecf-6375-545c-9487-332b8808ed9d
-- title:
--   Tw Conj: coef At of tw Adm
-- statement:
--   The Tw Conj construction uses the coef At of tw Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjCoefAt.lean#L90-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjCoefAt.lean#L90-L131

import Mathlib
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_0d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefScale
import Definitions.hex_f7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComplexLinearExtensionCoefficientMap
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtension
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadPrimeMemExceptionalSet
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatement
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteSideRealisationsCoefMapDifferRootOfUnityStatement
import Definitions.hex_d6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientPolynomialGLFunctionNeZeroStatement
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGeneration
import Definitions.hex_33.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjCoefAt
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TwConj
open GlobalTheory.ConjTwist
set_option maxHeartbeats 4000000

theorem GlobalTheory.BigOn.Exp.TwConj.coefAt_of_twAdm : TwAdm → CoefAt := by sorry
