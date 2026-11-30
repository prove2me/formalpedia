-- Prove2me | Theorems.hex_14.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromBlocks
-- name    : Formalism.FourierDecayAlt.P.PBI.ms_fromBlocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:04:53.430651+00:00
-- url     : https://prove2.me/theorems/149bcfec-f3f9-5337-9691-3a8fd55b58b6
-- title:
--   PBI: ms from Blocks
-- statement:
--   The PBI construction uses the ms from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L24-L32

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

theorem Formalism.FourierDecayAlt.P.PBI.ms_fromBlocks {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    {A : E → Matrix m₁ n₁ ℂ} {B : E → Matrix m₁ n₂ ℂ} {C : E → Matrix m₂ n₁ ℂ} {D : E → Matrix m₂ n₂ ℂ}
    (hA : MS A x) (hB : MS B x) (hC : MS C x) (hD : MS D x) :
    MS (fun y => Matrix.fromBlocks (A y) (B y) (C y) (D y)) x := by sorry
