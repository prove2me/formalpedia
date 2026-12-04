-- Prove2me | Theorems.hex_44.hex_67.Thm_GlobalTheory_HolDS_torus_mul_single
-- name    : GlobalTheory.HolDS.torus_mul_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:12:58.828961+00:00
-- url     : https://prove2.me/theorems/4467719f-c460-520e-9538-a15d38a61536
-- title:
--   Hol DS: torus mul single
-- statement:
--   The Hol DS construction uses the torus mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HolomorphicDiscreteSeries.lean#L70-L85

import Mathlib
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta
open GlobalTheory GlobalTheory.HolDS
open Formalism.L2.NTheta
variable {n : ℕ}

theorem GlobalTheory.HolDS.torus_mul_single (θ : Fin n → ℝ) (a b : Fin n) :
    (Matrix.diagonal fun c => Complex.exp ((θ c : ℂ) * Complex.I)) * Matrix.single a b (1 : ℂ) =
      Complex.exp (((∑ c, root a b c * θ c : ℝ) : ℂ) * Complex.I) •
        (Matrix.single a b (1 : ℂ) * Matrix.diagonal fun c => Complex.exp ((θ c : ℂ) * Complex.I)) := by sorry
