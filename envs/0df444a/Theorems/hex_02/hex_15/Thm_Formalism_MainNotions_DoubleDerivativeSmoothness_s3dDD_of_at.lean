-- Prove2me | Theorems.hex_02.hex_15.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_s3dDD_of_at
-- name    : Formalism.MainNotions.DoubleDerivativeSmoothness.s3dDD_of_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:21:22.69805+00:00
-- url     : https://prove2.me/theorems/02155849-e06d-5e1c-b2ac-ca1da5549ad2
-- title:
--   Double Derivative Smoothness: s3d DD of at
-- statement:
--   The Double Derivative Smoothness construction uses the s3d DD of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L37-L58

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem Formalism.MainNotions.DoubleDerivativeSmoothness.s3dDD_of_at {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
    {μW μN μG νq : Measure (Mt k r)} {σ : Mx k r → (H →L[ℂ] H)} {w0 : H}
    (hAt : atFormAtPoint z c π μW μN μG νq σ) (hSm : DDSmoothAt σ w0) (hE : ExtDDAt z c π μW μN σ w0)
    (hK : KZeroAt z c π σ) : DoubleCosetSpanBesselBound z c π μW μN μG νq σ w0 := by sorry
