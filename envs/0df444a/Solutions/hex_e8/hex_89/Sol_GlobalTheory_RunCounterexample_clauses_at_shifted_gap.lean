-- Prove2me | solution 1 for GlobalTheory.RunCounterexample.clauses_at_shifted_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:59:24.437598+00:00
-- url     : https://prove2.me/submissions/fecb8ebc-ebe6-4ebe-9ccf-f1cdccbb660e

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
import Theorems.hex_1b.hex_18.Thm_GlobalTheory_RunCounterexample_last_plus
import Theorems.hex_cd.hex_42.Thm_GlobalTheory_RunCounterexample_last_minus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunCounterexample
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.RunCounterexample
theorem _root_.solution (T : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    4 * (T.TO : ℝ) ^ 2 + D.R.t + 1 ≤ LevelStarExponents.h0 L - 4 ∧
    (∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 →
      (LevelStarExponents.h0 L - 4) / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ ((Cons.kaR T hK j).aP τ i : ℝ)) ∧
    (∀ τ (i : Fin (D.R.sigW j).2), i.1 + 1 = (D.R.sigW j).2 →
      (LevelStarExponents.h0 L - 4) / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ ((Cons.kaR T hK j).aM τ i : ℝ)) := by
  have ht : (5 : ℝ) ≤ D.R.t := by
    have := D.R.rank_add_five_le
    exact_mod_cast (by omega : 5 ≤ D.R.t)
  refine ⟨by have := T.heightBound_ge_order_sq; linarith, fun τ i hi => ?_, fun τ i hi => ?_⟩
  · have hc := abs_le.1 (P.e_centred τ ⟨j - 1, by omega⟩)
    unfold Cons.kaR
    rw [last_plus hK _ h1 h2 τ i hi]
    linarith [hc.1]
  · have h3 : j < D.R.m := by
      have hs : (D.R.sigW j).2 = D.R.m - j := rfl
      omega
    have hc := abs_le.1 (P.e_centred τ ⟨j - 1, by omega⟩)
    have hg := (P.nodes_gap τ (j - 1) (by omega)).1
    have hx : (⟨j - 1 + 1, by omega⟩ : Fin D.R.m) = ⟨j, h3⟩ := Fin.ext (by show j - 1 + 1 = j; omega)
    rw [hx] at hg
    unfold Cons.kaR
    rw [last_minus hK _ h1 h3 τ i hi]
    push_cast at hc hg ⊢
    linarith [hc.2]
end GlobalTheory.RunCounterexample
