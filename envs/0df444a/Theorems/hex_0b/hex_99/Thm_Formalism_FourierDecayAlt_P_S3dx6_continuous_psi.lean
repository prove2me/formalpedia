-- Prove2me | Theorems.hex_0b.hex_99.Thm_Formalism_FourierDecayAlt_P_S3dx6_continuous_psi
-- name    : Formalism.FourierDecayAlt.P.S3dx6.continuous_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:30:07.821863+00:00
-- url     : https://prove2.me/theorems/0b99b36f-8710-5be4-b2e7-58167989f8f2
-- title:
--   S3dx6: continuous psi
-- statement:
--   The S3dx6 construction uses the continuous psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrablePhiF.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrablePhiF.lean#L20-L25

import Definitions.hex_15.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg
import Definitions.hex_98.hex_7d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.S3dx6.continuous_psi (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) :
    Continuous fun g : Mt k r => psi k r z c (Matrix.of g) := by sorry
