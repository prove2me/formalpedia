-- Prove2me | Theorems.hex_08.hex_f1.Thm_Formalism_MainNotions_flipTwoThree_b_opSq_le_ptB
-- name    : Formalism.MainNotions.flipTwoThree.b_opSq_le_ptB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:47.523826+00:00
-- url     : https://prove2.me/theorems/08f1333d-719b-50e5-b478-743c636c1b67
-- title:
--   flip Two Three: b op Sq le pt B
-- statement:
--   The flip Two Three construction uses the b op Sq le pt B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L346-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L346-L350

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_opSq_le_ptB (D : D7) (h6 : adm6 D) (u : D.what₂.Word) (hP : (D.fm u).PRat) (s : D.what₂.LL →+* ℂ) :
    opSq D ((D.fm u).lat D.R.m) (D.fm u).ptLat s ((D.fm u).PtL hP) ≤ ptB D u := by sorry
