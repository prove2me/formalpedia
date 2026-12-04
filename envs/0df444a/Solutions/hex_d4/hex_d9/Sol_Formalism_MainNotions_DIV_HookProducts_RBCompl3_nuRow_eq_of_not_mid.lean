-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.nuRow_eq_of_not_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:50.328274+00:00
-- url     : https://prove2.me/submissions/ec1fbde0-ffc1-4d2e-bab3-8f163a48eeb5

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) (r : ℕ)
    (hr : ¬ (1 ≤ r ∧ r + 1 < D.R.k)) : DV.nuRow D u j τ r = DV.nuRow D u' j τ r := by
  have hs : DV.srcPar D u τ r = DV.srcPar D u' τ r := by
    unfold DV.srcPar
    by_cases hk : r < D.R.k
    · rw [dif_pos hk, dif_pos hk]
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [D.hcW_first u τ hk, D.hcW_first u' τ hk]
      · have hr' : r = D.R.k - 1 := by omega
        have hfin : (⟨r, hk⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ := Fin.ext hr'
        rw [hfin, D.hcW_last u τ (by omega), D.hcW_last u' τ (by omega)]
    · rw [dif_neg hk, dif_neg hk, D.hcW_e u τ, D.hcW_e u' τ]
  unfold DV.nuRow
  rw [hs]
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
