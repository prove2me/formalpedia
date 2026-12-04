-- Prove2me | Theorems.hex_08.hex_f8.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_djU_mul_UW
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.djU_mul_UW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:45.336076+00:00
-- url     : https://prove2.me/theorems/08f8c25a-da84-5d28-ad8d-032e62ea7666
-- title:
--   Left Fubini Lemmas: dj U mul UW
-- statement:
--   The Left Fubini Lemmas construction uses the dj U mul UW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L175-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBZero.lean#L175-L195

import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p m : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.djU_mul_UW (z : Fin (2 * (p + m) + k + 1) → ℂ) (g h : B.Mat k (p + m)) (hh : h ∈ UWset k (p + m) z) :
    U.DjU k p m (g * h) = U.DjU k p m g := by sorry
