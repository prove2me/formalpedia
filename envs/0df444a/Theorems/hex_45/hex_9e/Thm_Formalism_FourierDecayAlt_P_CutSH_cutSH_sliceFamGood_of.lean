-- Prove2me | Theorems.hex_45.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutSH_cutSH_sliceFamGood_of
-- name    : Formalism.FourierDecayAlt.P.CutSH.cutSH_sliceFamGood_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:57:20.2283+00:00
-- url     : https://prove2.me/theorems/459e9b47-0080-580b-99a1-943bfa557fbc
-- title:
--   Cut SH: cut SH slice Fam Good of
-- statement:
--   The Cut SH construction uses the cut SH slice Fam Good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGAsm.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGAsm.lean#L174-L176

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtGV
import Definitions.hex_2b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGCkExt
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH

theorem Formalism.FourierDecayAlt.P.CutSH.cutSH_sliceFamGood_of (hGf : SFG.GfStep) (hRP : SFG.RadProper) (hPS : SFG.ParamSmooth)
    (hPt : SFG.PtSmooth) : SliceFamGood := by sorry
