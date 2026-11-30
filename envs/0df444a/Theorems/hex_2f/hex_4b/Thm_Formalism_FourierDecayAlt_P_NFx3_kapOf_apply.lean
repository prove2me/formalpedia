-- Prove2me | Theorems.hex_2f.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx3_kapOf_apply
-- name    : Formalism.FourierDecayAlt.P.NFx3.kapOf_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:22.3419+00:00
-- url     : https://prove2.me/theorems/2f4b413d-6894-5e21-a1cb-3fb239f0eeaa
-- title:
--   NFx3: kap Of apply
-- statement:
--   The NFx3 construction uses the kap Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L558-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L558-L560

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.FourierDecayAlt.P.NFx3.kapOf_apply (Pj : ι → Module.End ℂ V) (hs : ∑ i, Pj i = 1)
    (ho : ∀ i j, Pj i * Pj j = if i = j then Pj i else 0) (f : ι → ℂ) :
    kapOf Pj hs ho f = Q.mkP (∑ i, f i • Pj i) (∑ i, star (f i) • Pj i) := by sorry
