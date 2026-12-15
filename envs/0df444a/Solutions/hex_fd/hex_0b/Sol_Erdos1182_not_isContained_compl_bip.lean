-- Prove2me | solution 1 for Erdos1182.not_isContained_compl_bip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.582555+00:00
-- url     : https://prove2.me/submissions/c88f49d6-2434-4807-ad25-fdcac81551c2

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
theorem solution {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ¬ G.IsContained (bip n N)ᶜ := by
  classical
  rintro ⟨g⟩
  have hn : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin n)
  set side : Fin n → Prop := fun v => (g.toHom v).val < n - 1
  -- adjacent vertices land on the same side
  have hwalk : ∀ {u v} (p : G.Walk u v), side u ↔ side v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih =>
      have := g.toHom.map_adj h
      simp only [SimpleGraph.compl_adj, bip, ne_eq, not_not] at this
      exact (propext_iff.mp this.2).trans ih
  have hall : ∀ v, side v ↔ side ⟨0, hn⟩ := fun v =>
    hwalk ((hG.preconnected v ⟨0, hn⟩).some)
  -- the image lies in one side, which has at most `n - 1` elements
  set T : Finset (Fin N) := if side ⟨0, hn⟩ then univ.filter (fun w => w.val < n - 1)
    else univ.filter (fun w => ¬ w.val < n - 1)
  have himg : univ.image g.toHom ⊆ T := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := mem_image.mp hw
    have := hall v
    by_cases h0 : side ⟨0, hn⟩
    · simp only [T, if_pos h0, mem_filter, mem_univ, true_and]; exact this.mpr h0
    · simp only [T, if_neg h0, mem_filter, mem_univ, true_and]; exact fun h => h0 (this.mp h)
  have hT : T.card ≤ n - 1 := by
    by_cases h0 : side ⟨0, hn⟩
    · simp only [T, if_pos h0]
      calc (univ.filter (fun w : Fin N => w.val < n - 1)).card ≤ (range (n - 1)).card := by
            apply card_le_card_of_injOn (fun w => w.val)
            · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw
              simpa using hw
            · intro a _ b _ h; exact Fin.ext h
        _ = n - 1 := card_range _
    · simp only [T, if_neg h0]
      calc (univ.filter (fun w : Fin N => ¬ w.val < n - 1)).card
          ≤ (range (N - (n - 1))).card := by
            apply card_le_card_of_injOn (fun w => w.val - (n - 1))
            · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw
              simp only [coe_range, Set.mem_Iio]; have := w.isLt; lia
            · intro a ha b hb h
              simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
              exact Fin.ext (by simp only at h; lia)
        _ ≤ n - 1 := by rw [card_range]; lia
  have := card_le_card himg
  rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin] at this
  lia
