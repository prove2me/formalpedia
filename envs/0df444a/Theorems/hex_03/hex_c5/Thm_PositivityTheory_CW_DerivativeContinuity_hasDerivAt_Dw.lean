-- Prove2me | Theorems.hex_03.hex_c5.Thm_PositivityTheory_CW_DerivativeContinuity_hasDerivAt_Dw
-- name    : PositivityTheory.CW.DerivativeContinuity.hasDerivAt_Dw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:00.009565+00:00
-- url     : https://prove2.me/theorems/03c5801b-2da5-5207-9236-2d9c699c0073
-- title:
--   Derivative Continuity: has Deriv At Dw
-- statement:
--   The Derivative Continuity construction uses the has Deriv At Dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZeroOnDense.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/ZeroOnDense.lean#L21-L50

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_30.hex_1d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
import Theorems.hex_81.hex_af.Thm_GlobalTheory_TypeSum_Std_hasDerivAt_Dw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.DerivativeContinuity
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem PositivityTheory.CW.DerivativeContinuity.hasDerivAt_Dw (hU : IsURepOn (UJset ε) σ) (hI : IsIrredOn (UJset ε) σ) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) {X : Mx n} (hX : X ∈ lieSet ε) :
    HasDerivAt (fun t : ℝ => Dw σ l (σ (NormedSpace.exp (t • X)) w)) (Dw σ l (dRep σ X w)) 0 := by sorry
