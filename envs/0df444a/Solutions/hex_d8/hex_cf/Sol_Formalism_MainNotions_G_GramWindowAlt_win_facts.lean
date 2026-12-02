-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.win_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:41.416166+00:00
-- url     : https://prove2.me/submissions/f3eb85fa-be8f-4d20-8904-8a8006dbea0f

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Theorems.hex_75.hex_9d.Thm_Formalism_MainNotions_G_GramWindowAlt_a_mem_win
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (hS : SegFacts C0 CE1 CE2 X) :
    (X.L.a : ℝ) / (X.L.k * X.L.Y) ≤ (X.winA.card : ℝ) ∧ X.winA.card ≤ X.L.a + 1 := by
  have hF := hS.hF
  have hmem := a_mem_win hS
  unfold flipOneThree.Inst.winA at hmem ⊢
  rw [Nat.card_Icc]
  have haF := (Finset.mem_Icc.mp hmem).2
  have hlt := Nat.lt_floor_add_one ((X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa)
  have hle : ((⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ : ℕ) : ℝ) ≤ 2 * X.L.a :=
    (Nat.floor_le hF.win0).trans hF.win_le
  have hleN : ⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ ≤ 2 * X.L.a := by exact_mod_cast hle
  constructor
  · rw [Nat.cast_sub (by omega)]
    push_cast
    linarith [hS.xa0]
  · omega
end Formalism.MainNotions.G.GramWindowAlt
