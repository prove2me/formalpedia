-- Prove2me | Theorems.hex_3b.hex_cd.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_sq2_unitOf_eq_one_of_sq2_eq_div
-- name    : Formalism.FourierDecayAlt.P.AdmissibleLieWords.sq2_unitOf_eq_one_of_sq2_eq_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T16:27:02.870524+00:00
-- url     : https://prove2.me/theorems/3bcd097c-659c-4f06-ac21-fcd544d1cc68
-- title:
--   Admissible Lie Words: sq2 unit Of eq one of sq2 eq div
-- statement:
--   The Admissible Lie Words construction uses the sq2 unit Of eq one of sq2 eq div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Sq2UnitOfEqOneOfSq2EqDiv.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Sq2UnitOfEqOneOfSq2EqDiv.lean#L33-L38

import Definitions.hex_79.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfUnitWords
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Manifold Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.AdmissibleLieWords.sq2_unitOf_eq_one_of_sq2_eq_div {m : ℕ} {T Gv : ℝ} (hT : 0 < T) (hG : 0 < Gv) {v : Fin m → ℂ} (hv : C6.sq2 v = Gv / T) :
    C6.sq2 (C6.unitOf T Gv v) = 1 := by sorry
