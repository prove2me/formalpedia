-- Prove2me | solution 1 for WeakStrongMSR.lemma_3_32
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:07.578153+00:00
-- url     : https://prove2.me/submissions/d1c74fc8-82c0-455d-b9e4-b377db50d85d

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_89.hex_f7.Def_MinSumRadiiPTAS_Main_Basic
import Definitions.hex_45.hex_14.Def_WeakStrongMSR_Model
import Definitions.hex_fc.hex_9a.Def_WeakStrongMSR_Compress

open scoped Classical
open WeakStrongMSR MinSumRadiiPTAS.Main

set_option autoImplicit false

private lemma restricted_radius_le {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : MinSumClust.IsMetric d) {S C D : Finset (Fin n)}
    (hS : D ⊆ S) (hC : D ⊆ C) : radOn d S D ≤ 2 * rad d C := by
  by_cases hc : C.Nonempty
  · have hu : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨hc.choose, Finset.mem_univ _⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' hu (fun z => C.sup' hc (d z))
    rw [rad, dif_pos hc, hp, two_mul, radOn]
    split
    · next h =>
        obtain ⟨a, ha⟩ := h.1
        refine (Finset.inf'_le _ (hS ha)).trans ?_
        apply Finset.sup'_le
        intro x hx
        calc
          d a x ≤ d a p + d p x := hd.1.2.2.2 a p x
          _ = d p a + d p x := by rw [hd.1.2.2.1 a p]
          _ ≤ C.sup' hc (d p) + C.sup' hc (d p) :=
            add_le_add (Finset.le_sup' (d p) (hC ha)) (Finset.le_sup' (d p) (hC hx))
    · have hnonneg : 0 ≤ C.sup' hc (d p) :=
        (hd.1.2.1 p hc.choose).trans (Finset.le_sup' (d p) hc.choose_spec)
      exact add_nonneg hnonneg hnonneg
  · have hempty : ¬ (D.Nonempty ∧ S.Nonempty) := fun h => hc (h.1.mono hC)
    rw [radOn, dif_neg hempty, rad, dif_neg hc, mul_zero]

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsMetric d) (k : ℕ)
    (hk : 1 ≤ k) (S : Finset (Fin n)) :
    optOn d k S ≤ 2 * MinSumRadiiPTAS.Main.msrOpt d k := by
  have h : (Finset.univ : Finset (Fin n → Fin k)).Nonempty :=
    ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨σ, hσ, hopt⟩ := Finset.exists_mem_eq_inf' h (msrCost d)
  rw [optOn, msrOpt, dif_pos h, dif_pos h, hopt]
  refine (Finset.inf'_le _ hσ).trans ?_
  rw [msrCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => restricted_radius_le hd (Finset.filter_subset _ _) ?_
  exact Finset.filter_subset_filter _ (Finset.subset_univ S)
