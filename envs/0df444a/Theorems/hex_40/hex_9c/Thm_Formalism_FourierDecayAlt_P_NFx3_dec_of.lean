-- Prove2me | Theorems.hex_40.hex_9c.Thm_Formalism_FourierDecayAlt_P_NFx3_dec_of
-- name    : Formalism.FourierDecayAlt.P.NFx3.dec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:13.980558+00:00
-- url     : https://prove2.me/theorems/409ca3ba-ce8e-5f6a-9209-da5384e83cec
-- title:
--   NFx3: dec of
-- statement:
--   The NFx3 construction uses the dec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L348-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L348-L358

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.dec_of (hT22 : RadialDecompositionSpectral) (hpl : IsPlace P z z' π π') (Φ : RadSp P.k P.r z z' π π')
    {c : Fin P.r → ℂ} (hc : c ∈ OmX P.r) :
    ∃ dec : M.Ty P → Mx P.k P.r → (Wq →L[ℂ] Wp),
      (∀ σ, SmoothLev P.k P.r (Fin.last P.r) (Qx5.Dp P.k P.r z z') (dec σ)) ∧
      (∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = ∑ σ, (1 : ℂ) • dec σ g) ∧
      ∀ (σ : M.Ty P) (Y : ℂ), ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * M.xC P σ Y) • dec σ g := by sorry
