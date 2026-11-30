-- Prove2me | Theorems.hex_1a.hex_9d.Thm_Formalism_FourierDecayAlt_P_Wd6_rel_plus
-- name    : Formalism.FourierDecayAlt.P.Wd6.rel_plus
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:46:00.424005+00:00
-- url     : https://prove2.me/theorems/1a9d7497-e07c-4f50-99fc-e5a801a3d4a2
-- title:
--   Wd6: rel plus
-- statement:
--   The Wd6 construction uses the rel plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EntryCommuteTransposedRMatrix.lean#L377-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EntryCommuteTransposedRMatrix.lean#L377-L382

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd6
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.Wd6.rel_plus {σ : Site A} (hσ : IsSite σ) (Y Ya : K) : Rel (Ts σ Y) (Ts σ Ya) (Y - Ya) := by sorry
