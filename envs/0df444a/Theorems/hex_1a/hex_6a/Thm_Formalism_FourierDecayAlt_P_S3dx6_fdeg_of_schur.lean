-- Prove2me | Theorems.hex_1a.hex_6a.Thm_Formalism_FourierDecayAlt_P_S3dx6_fdeg_of_schur
-- name    : Formalism.FourierDecayAlt.P.S3dx6.fdeg_of_schur
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:46.040093+00:00
-- url     : https://prove2.me/theorems/1a6aad8c-23a6-5ee0-a3e2-6066059a8132
-- title:
--   S3dx6: fdeg of schur
-- statement:
--   The S3dx6 construction uses the fdeg of schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FdegOfSchur.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FdegOfSchur.lean#L20-L41

import Definitions.hex_98.hex_7d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
import Definitions.hex_ce.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FdegOfSchur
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
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx6.fdeg_of_schur {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
    {μG : Measure (Mt k r)} {w0 : H} (hw : w0 ≠ 0) {d : ℝ} (hd : 0 < d)
    (hS : ∫ x, ⟪w0, σ (Matrix.of x) w0⟫_ℂ * star ⟪w0, σ (Matrix.of x) w0⟫_ℂ ∂μG =
      ⟪w0, w0⟫_ℂ * ⟪w0, w0⟫_ℂ / (d : ℂ)) :
    PI.BesselPeriodGGP.fdegH μG σ w0 = d := by sorry
