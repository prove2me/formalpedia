-- Prove2me | Theorems.hex_0a.hex_d8.Thm_PositivityTheory_Rg_BcB_G3_LocGoodP_nrmL_mem
-- name    : PositivityTheory.Rg.BcB.G3.LocGoodP.nrmL_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:16.918485+00:00
-- url     : https://prove2.me/theorems/0ad85a76-72df-5249-b178-d83a8badbe30
-- title:
--   Loc Good P: nrm L mem
-- statement:
--   The Loc Good P construction uses the nrm L mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PLocGood.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PLocGood.lean#L16-L24

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegers
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGL
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizer
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_b1.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PLocGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.LocGoodP

theorem PositivityTheory.Rg.BcB.G3.LocGoodP.nrmL_mem {E : Type} [Field E] [NumberField E] [IsCMField E] (hU : Unr E) (n : ℕ) (w : Pl E)
    (z : GLw n w) (hz : z ∈ GlobalTheory.LFun.KGL w n) : nrmL n w z ∈ GlobalTheory.LFun.KGL w n := by sorry
