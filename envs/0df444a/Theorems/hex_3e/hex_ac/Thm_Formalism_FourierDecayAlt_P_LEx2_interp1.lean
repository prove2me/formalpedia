-- Prove2me | Theorems.hex_3e.hex_ac.Thm_Formalism_FourierDecayAlt_P_LEx2_interp1
-- name    : Formalism.FourierDecayAlt.P.LEx2.interp1
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:23:10.179376+00:00
-- url     : https://prove2.me/theorems/3eace483-c6c9-4264-9bce-a3ac59e78420
-- title:
--   LEx2: interp1
-- statement:
--   The LEx2 construction uses the interp1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightedL2BoundedMul.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightedL2BoundedMul.lean#L9-L17

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_fa.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasIterDeriv
import Definitions.hex_11.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaLimit
import Definitions.hex_70.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2BoundedMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx2
open Formalism.FourierDecayAlt.LE
open MeasureTheory Filter Topology Finset

theorem Formalism.FourierDecayAlt.P.LEx2.interp1 (s : Finset ℝ) (n k : ℕ) (hs : s.card = n + 1) (hk : k ≤ n) (y : ℝ) :
    y ^ k = ∑ x ∈ s, (Lagrange.basis s id x).eval y * x ^ k := by sorry
