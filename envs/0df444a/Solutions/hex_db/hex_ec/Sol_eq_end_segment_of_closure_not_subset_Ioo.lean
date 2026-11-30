-- Prove2me | solution 1 for eq_end_segment_of_closure_not_subset_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:32:32.179726+00:00
-- url     : https://prove2.me/submissions/401ada1d-622d-4dad-a2fc-5f77b6c1cf2f

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_a3.hex_bf.Thm_classify_connected_nnreal_interval


set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution {u v : NNReal} {A : Set NNReal}
    (hA : A ⊆ Ioo u v) (hAo : IsOpen A) (hAc : IsConnected A)
    (hesc : ¬ closure A ⊆ Ioo u v) :
    (∃ p, u ≤ p ∧ p < v ∧ A = Ioo p v) ∨ (∃ q, u < q ∧ q ≤ v ∧ A = Ioo u q) := by
  obtain ⟨e, heA, hev⟩ := not_subset.mp hesc
  obtain ⟨a, ha⟩ := hAc.nonempty
  rcases classify_connected_nnreal_interval A hAo hAc with ⟨p, q, hpq⟩ | ⟨q, hq⟩ | ⟨p, hp⟩ | h
  · -- `A = Ioo p q`: the escape point pins one endpoint
    have hpq' : p < q := by
      have ha' : a ∈ Ioo p q := hpq.symm ▸ ha
      exact lt_trans ha'.1 ha'.2
    have hup : u ≤ p := by
      by_contra hup
      push Not at hup
      obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min_iff.mpr ⟨hpq', hup⟩ : p < min q u)
      have htA : t ∈ A := hpq ▸ mem_Ioo.mpr ⟨ht1, lt_of_lt_of_le ht2 (min_le_left q u)⟩
      exact absurd (hA htA).1 (not_lt.mpr (le_trans ht2.le (min_le_right q u)))
    have hqv : q ≤ v := by
      by_contra hqv
      push Not at hqv
      obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt_iff.mpr ⟨hpq', hqv⟩ : max p v < q)
      have htA : t ∈ A := hpq ▸ mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_left p v) ht1, ht2⟩
      exact absurd (hA htA).2 (not_lt.mpr (le_trans (le_max_right p v) ht1.le))
    have hclA : closure A = Icc p q := by
      rw [← hpq]
      exact closure_Ioo hpq'.ne
    have heIcc : e ∈ Icc p q := hclA ▸ heA
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hev
    rcases hev with heu | hve
    · -- `e ≤ u`: the lower endpoint is `u`
      have hpu : p = u := le_antisymm (le_trans heIcc.1 heu) hup
      exact Or.inr ⟨q, hpu ▸ hpq', hqv, by rw [← hpq, hpu]⟩
    · -- `v ≤ e`: the upper endpoint is `v`
      have hqveq : q = v := le_antisymm hqv (le_trans hve heIcc.2)
      exact Or.inl ⟨p, hup, hqveq ▸ hpq', by rw [← hpq, hqveq]⟩
  · -- `A = Iio q`: contains `0`, but `A ⊆ Ioo u v` — impossible
    exfalso
    have h0q : (0 : NNReal) < q :=
      lt_of_le_of_lt (zero_le : (0 : NNReal) ≤ a)
        (mem_Iio.mp (hq.symm ▸ ha : a ∈ Iio q))
    have h0A : (0 : NNReal) ∈ A := hq ▸ mem_Iio.mpr h0q
    exact absurd (hA h0A).1 (not_lt.mpr (zero_le : (0 : NNReal) ≤ u))
  · -- `A = Ioi p`: unbounded, contradiction
    exfalso
    have h1 : max (p + 1) v ∈ A :=
      hp ▸ mem_Ioi.mpr (lt_of_lt_of_le (lt_add_one p) (le_max_left _ _))
    exact absurd (hA h1).2 (not_lt.mpr (le_max_right _ _))
  · -- `A = univ`: unbounded, contradiction
    exfalso
    have h1 : v ∈ A := h.symm ▸ mem_univ v
    exact lt_irrefl v (hA h1).2
