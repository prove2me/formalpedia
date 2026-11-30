-- Prove2me | Theorems.hex_3e.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromCols
-- name    : Formalism.FourierDecayAlt.P.PBI.ms_fromCols
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:04:55.601494+00:00
-- url     : https://prove2.me/theorems/3e4e6c09-fff1-5a7b-8c1f-cca315ed0596
-- title:
--   PBI: ms from Cols
-- statement:
--   The PBI construction uses the ms from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L41-L47

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]

theorem Formalism.FourierDecayAlt.P.PBI.ms_fromCols {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A : E → Matrix m n₁ ℂ} {B : E → Matrix m n₂ ℂ} (hA : MS A x) (hB : MS B x) :
    MS (fun y => Matrix.fromCols (A y) (B y)) x := by sorry
