-- Prove2me | Theorems.hex_38.hex_76.Thm_Formalism_MainNotions_BridgeCPX_coef_bound
-- name    : Formalism.MainNotions.BridgeCPX.coef_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:59:20.250108+00:00
-- url     : https://prove2.me/theorems/3876b771-4f3a-4e3c-bcaf-981b9db69745
-- title:
--   Bridge CPX: coef bound
-- statement:
--   The Bridge CPX construction uses the coef bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L205-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L205-L285

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Formalism.MainNotions.BridgeCPX.coef_bound {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H)
    {A C0 : ℝ} (hA : 0 ≤ A) (hC0 : 0 ≤ C0)
    (hdec : ∀ g : UJ ε, ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ C0 * Real.sqrt (hs (umat g)) ^ (-A))
    {Φ Φ' : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) (hΦ' : IsTest Φ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : UJ ε, ‖⟪vec ε σ w Φ', σ (umat g) (vec ε σ w Φ)⟫_ℂ‖ ≤ C * Real.sqrt (hs (umat g)) ^ (-A) := by sorry
