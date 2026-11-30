-- Prove2me | Theorems.hex_34.hex_c5.Thm_PI_WBL_NIS_normId_smDD
-- name    : PI.WBL.NIS.normId_smDD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:01:11.398926+00:00
-- url     : https://prove2.me/theorems/34c5fe29-7a17-5692-b706-1bae85d918e8
-- title:
--   NIS: norm Id sm DD
-- statement:
--   The NIS construction uses the norm Id sm DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdSm.lean#L182-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdSm.lean#L182-L203

import Definitions.hex_92.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdDec
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_2a.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW Formalism.MainNotions.InverseNormDecayBounds Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]

theorem PI.WBL.NIS.normId_smDD {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
    {μW μN μG ν : Measure (Mt k r)} {σ : Mx k r → (H →L[ℂ] H)}
    (hG : GHyp z π μW μN μG ν σ)
    (hGr : Cv.GrpF k r z) (hSg : Cv.SigU σ) (hPi : Cv.PiU z π) (hPs : Cv.PsiF k r z c) (hM : Cv.MeasF z π μW μN)
    (hS : SchurOn μG σ) {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    (hds : IsDSHpk k r ε lam σ) {w0 : H} (hw0 : IsLowUnitH k r ε lam σ w0) {a : ℝ} (ha : 1 ≤ a)
    (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) (hI : DecInfAt σ a)
    (hGg : Integrable (fun x : Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-((a - 1) / 2))) μG)
    (hSS : Integrable (fun p : Mt k r × Mt k r =>
      Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-((a - 1) / 2))) (μW.prod μN))
    {u v : H} (hu : u ∈ smoothVecs (k := k) (r := r) σ) (hu0 : u ≠ 0) (hv : v ∈ DDsp σ w0) (ξ : Wp) :
    Integrable (fun x : Mt k r => ‖be z c π μW μN σ (σ (Matrix.of x) u) v ξ‖ ^ 2) ν ∧
    ∫ x, ‖be z c π μW μN σ (σ (Matrix.of x) u) v ξ‖ ^ 2 ∂ν =
      ‖u‖ ^ 2 * (⟪be z c π μW μN σ v v ξ, ξ⟫_ℂ).re / fdegH μG σ u ∧
    ∫⁻ x, (‖be z c π μW μN σ (σ (Matrix.of x) u) v ξ‖₊ : ℝ≥0∞) ^ 2 ∂ν =
      ENNReal.ofReal (‖u‖ ^ 2 * (⟪be z c π μW μN σ v v ξ, ξ⟫_ℂ).re / fdegH μG σ u) := by sorry
