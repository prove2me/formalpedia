-- Prove2me | Theorems.hex_23.hex_c3.Thm_P2M_RH_Formalism_FourierDecayAlt_P_CutBP_normC_one_25b75176d890cfb7
-- name    : P2M_RH_Formalism_FourierDecayAlt_P_CutBP_normC_one_25b75176d890cfb7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:21:29.753613+00:00
-- url     : https://prove2.me/theorems/23c30ba1-dfbe-5938-aa66-a1feec1e147a
-- title:
--   P2 M RH Formalism Fourier Decay Alt P Cut BP norm C one 25b75176d890cfb7: P2 M RH Formalism Fourier Decay Alt P Cut BP norm C one 25b75176d890cfb7
-- statement:
--   The P2 M RH Formalism Fourier Decay Alt P Cut BP norm C one 25b75176d890cfb7 construction uses the P2 M RH Formalism Fourier Decay Alt P Cut BP norm C one 25b75176d890cfb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopForm.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopForm.lean#L58-L62

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem P2M_RH_Formalism_FourierDecayAlt_P_CutBP_normC_one_25b75176d890cfb7 (w : List C.Letter) : TBB.normC (fun _ => 1) w = 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutBP».«normC_one» := P2M_RH_Formalism_FourierDecayAlt_P_CutBP_normC_one_25b75176d890cfb7
