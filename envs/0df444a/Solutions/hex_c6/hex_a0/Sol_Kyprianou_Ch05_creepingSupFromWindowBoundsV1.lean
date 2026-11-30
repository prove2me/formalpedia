-- Prove2me | solution 1 for Kyprianou.Ch05.creepingSupFromWindowBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:35:00.65699+00:00
-- url     : https://prove2.me/submissions/1a6ed2d2-a3ba-4564-9c25-1ebbb197135d

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- If the creeping mass at a fixed positive level is bounded by its arbitrarily accurate backward-window mass times the near-zero supremum, that supremum must equal one for every positive width. -/
theorem solution
    (p : ℝ → ℝ) (x : ℝ) (hx : 0 < x) (hp : 0 < p x)
    (hrange : ∀ y : ℝ, 0 ≤ p y ∧ p y ≤ 1)
    (hbound : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      p x ≤ (p x+δ)*sSup (p '' Ioo (0 : ℝ) ε)) :
    Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
  have heq (ε : ℝ) (hε : 0 < ε) : sSup (p '' Ioo 0 ε) = 1 := by
    have hne : (p '' Ioo 0 ε).Nonempty :=
      ⟨p (ε/2),⟨ε/2,⟨by linarith,by linarith⟩,rfl⟩⟩
    have hle : sSup (p '' Ioo 0 ε) ≤ 1 := by
      apply csSup_le hne
      rintro y ⟨z,hz,rfl⟩
      exact (hrange z).2
    have hn : 0 ≤ sSup (p '' Ioo 0 ε) := by
      obtain ⟨y,hy⟩ := hne
      obtain ⟨z,hz,rfl⟩ := hy
      exact (hrange z).1.trans (le_csSup ⟨1,by rintro y ⟨v,hv,rfl⟩; exact (hrange v).2⟩
        ⟨z,hz,rfl⟩)
    apply le_antisymm hle
    by_contra! ht
    let δ := p x*(1-sSup (p '' Ioo 0 ε))/2
    have hδ : 0 < δ := div_pos (mul_pos hp (sub_pos.mpr ht)) (by norm_num)
    have hh := hbound ε δ hε hδ
    have hmul : δ*sSup (p '' Ioo 0 ε) ≤ δ :=
      mul_le_of_le_one_right hδ.le hle
    dsimp [δ] at hmul hh
    nlinarith [mul_pos hp (sub_pos.mpr ht)]
  have hev : (fun ε : ℝ => sSup (p '' Ioo 0 ε)) =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heq ε hε
  exact tendsto_const_nhds.congr' hev.symm
