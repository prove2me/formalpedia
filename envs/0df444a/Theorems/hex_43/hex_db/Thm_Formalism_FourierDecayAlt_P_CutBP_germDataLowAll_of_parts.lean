-- Prove2me | Theorems.hex_43.hex_db.Thm_Formalism_FourierDecayAlt_P_CutBP_germDataLowAll_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutBP.germDataLowAll_of_parts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:34:59.477571+00:00
-- url     : https://prove2.me/theorems/43db6242-6b8e-5052-adb3-3292fbd0830a
-- title:
--   Cut BP: germ Data Low All of parts
-- statement:
--   The Cut BP construction uses the germ Data Low All of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowAsm.lean#L43-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowAsm.lean#L43-L198

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_8d.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinLeTruncatedExponential
import Definitions.hex_b2.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAsm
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
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.germDataLowAll_of_parts (hGr : GLGram) (hFi : GLFibre) (hCo : GLCont) (hGe : GLGerm) : GermDataLowAll := by sorry
