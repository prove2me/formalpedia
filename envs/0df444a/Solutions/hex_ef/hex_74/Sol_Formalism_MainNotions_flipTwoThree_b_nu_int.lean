-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_nu_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:18.103054+00:00
-- url     : https://prove2.me/submissions/e3a5837d-e9ce-4cf2-b5f2-84fbe107ceb5

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_e0.hex_de.Thm_Formalism_MainNotions_flipTwoThree_b_lam_eq
import Theorems.hex_97.hex_75.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) (i : Fin (D.R.N j)) :
    ∃ z : ℤ, 0 ≤ z ∧ nuLift D u τ j i = z := by
  have hi : i.1 < D.R.N D.R.m := lt_trans i.2 (b_N_lt D hj)
  refine ⟨((D.fm u).lam D.R.m τ).w ⟨i.1, hi⟩ - ((D.fm u).lam D.R.m τ).w ⟨D.R.N j, b_N_lt D hj⟩, ?_, ?_⟩
  · have := ((D.fm u).lam D.R.m τ).anti (show (⟨i.1, hi⟩ : Fin (D.R.N D.R.m)) ≤ ⟨D.R.N j, b_N_lt D hj⟩ from
      Fin.mk_le_mk.2 i.2.le)
    omega
  · unfold nuLift
    rw [b_wJ_eq D u τ hj, ← b_lam_eq D u D.R.m le_rfl τ ⟨i.1, hi⟩]
    push_cast
    ring
end Formalism.MainNotions.flipTwoThree
