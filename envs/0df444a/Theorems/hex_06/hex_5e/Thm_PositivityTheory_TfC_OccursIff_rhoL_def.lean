-- Prove2me | Theorems.hex_06.hex_5e.Thm_PositivityTheory_TfC_OccursIff_rhoL_def
-- name    : PositivityTheory.TfC.OccursIff.rhoL_def
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:00:54.479156+00:00
-- url     : https://prove2.me/theorems/065e3c31-03d2-5922-8c83-6cb3abd1b6a8
-- title:
--   Occurs Iff: rho L def
-- statement:
--   The Occurs Iff construction uses the rho L def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccursIff.lean#L80-L83

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.TfC.OccursIff.rhoL_def (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) (g : GL (Fin n) (w.adicCompletion K))
    (v : LL μ) :
    rhoL μ w g v = rightRegularRep (rationalGLOne K n) μ (MultiplicityOne.finProj K n (AdelicGLn.localEmbedding w g)) v := by sorry
