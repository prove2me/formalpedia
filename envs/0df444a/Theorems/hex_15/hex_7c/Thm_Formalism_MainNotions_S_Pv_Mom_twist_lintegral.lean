-- Prove2me | Theorems.hex_15.hex_7c.Thm_Formalism_MainNotions_S_Pv_Mom_twist_lintegral
-- name    : Formalism.MainNotions.S.Pv.Mom.twist_lintegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:53.395504+00:00
-- url     : https://prove2.me/theorems/157c40f5-759f-51e5-8ae7-9719a617a70d
-- title:
--   Mom: twist lintegral
-- statement:
--   The Mom construction uses the twist lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomInt2.lean#L33-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomInt2.lean#L33-L68

import Definitions.hex_be.hex_14.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomBf
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Definitions.hex_7f.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomInt2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.LowestKTypeMultiplicity
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem Formalism.MainNotions.S.Pv.Mom.twist_lintegral (hLN : Formalism.MainNotions.S.Pv.QuotUniq.QuotLeftNorm)
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UH (Hpk k r)) σ)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (c : ℂ)
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)}
    (hπ : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {B : H → Wp} (hB : IsBesselMapSm z (psi k r z c) σ π B)
    {μG μW ν : Measure (Mt k r)} (κN : ℝ≥0∞) (hG : IsHaarOn (UH (Hpk k r)) μG) (hW : IsHaarOn (UWset k r z) μW)
    (hS : IsHaarOn (Sset k r z) (muS μW (haarLie (Nset k r) κN)))
    (hq : IsQuotMeas μG (muS μW (haarLie (Nset k r) κN)) ν) {u : H} (hu : IsSmoothVec (k := k) (r := r) σ u)
    {Φ0 : (Fin (r + 1) → ℝ) → ℝ≥0∞} (hΦ0 : Measurable Φ0) :
    ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (twT k r) (σ (Matrix.of x) u))‖₊ : ℝ≥0∞) ^ 2 ∂ν =
      ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ℝ≥0∞) ^ 2 ∂ν := by sorry
