-- Prove2me | solution 1 for PositivityTheory.CW.DerivativeContinuity.continuousOn_Dw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:50.509573+00:00
-- url     : https://prove2.me/submissions/2d1209a2-e658-4827-a06c-903579a8fb4d

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_30.hex_1d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_ZeroOnDense
import Theorems.hex_57.hex_ac.Thm_GlobalTheory_CWGeneral_dense_smoothAll_of_irred
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_LowTypeDetermined_continuous_word_orbit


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
namespace PositivityTheory.CW.DerivativeContinuity
theorem _root_.solution (hU : IsURepOn (UJset ε) σ) (hI : IsIrredOn (UJset ε) σ) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) :
    ContinuousOn (fun g => Dw σ l (σ g w)) (UJset ε) :=
  continuousOn_iff_continuous_restrict.2
    (continuous_word_orbit (isUnit_Jm ε) hU (GlobalTheory.CWGeneral.dense_smoothAll_of_irred hU hI) continuous_subtype_val
      (fun t => t.2) l hl hw)
end PositivityTheory.CW.DerivativeContinuity
