-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.attemptS_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:41.994139+00:00
-- url     : https://prove2.me/submissions/49e8dad8-857e-4efa-bd57-3aa3be0f7bd5

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_fb.hex_85.Thm_RecoveryStorage3SUM_Variant_partS_law

set_option autoImplicit false

namespace RS3_F2b
open RecoveryStorage3SUM.Variant RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Adaptive
  RecoveryStorage3SUM.Param

lemma sum_range_getElem {α : Type} [DecidableEq α] (d : List α) (hd : d.Nodup) (F : α → ℝ) :
    ∑ v ∈ Finset.range d.length, (if h : v < d.length then F d[v] else 0) = ∑ x ∈ d.toFinset, F x := by
  refine Finset.sum_bij' (fun v hv => d[v]'(Finset.mem_range.mp hv)) (fun x _ => d.idxOf x)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv; simp
  · intro x hx; simpa [List.idxOf_lt_length_iff] using hx
  · intro v hv; exact hd.idxOf_getElem _ _
  · intro x hx; simp
  · intro v hv; simp [Finset.mem_range.mp hv]

lemma expect_map {α β : Type} (f : α → β) (s : Sampler α) (g : β → ℝ) :
    (s.map f).expect g = s.expect (fun a => g (f a)) := by
  unfold Sampler.map; rw [Sampler.expect_bind]; rfl

lemma unifAvg_prod {X Y : Type} (S : Finset X) (T : Finset Y) (h : X × Y → ℝ) :
    unifAvg (S ×ˢ T) h = unifAvg S (fun x => unifAvg T (fun y => h (x, y))) := by
  simp only [unifAvg, Finset.sum_product, Finset.card_product, ← Finset.sum_div, div_div]
  push_cast; rw [mul_comm]

lemma primesIn_nodup (Rp : ℕ) : (primesIn Rp).Nodup :=
  (List.nodup_range' ..).filter _

lemma primesIn_toFinset (Rp : ℕ) : (primesIn Rp).toFinset = primeSpaceP Rp := by
  ext p
  simp only [primesIn, primeSpaceP, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ico, two_mul]

lemma primeS_law (Rp : ℕ) (hRp : (primeSpaceP Rp).Nonempty) (f : ℕ → ℝ) :
    (primeS Rp).expect f = unifAvg (primeSpaceP Rp) f := by
  have hnd := primesIn_nodup Rp
  have hcard : (primeSpaceP Rp).card = (primesIn Rp).length := by
    rw [← primesIn_toFinset, List.toFinset_card_of_nodup hnd]
  have hpos : (primesIn Rp).length ≠ 0 := by
    rw [← hcard]; exact (Finset.card_pos.mpr hRp).ne'
  unfold primeS
  simp only [Sampler.expect, hpos, if_false]
  rw [unifAvg, hcard, ← primesIn_toFinset, ← sum_range_getElem _ hnd]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [dif_pos (Finset.mem_range.mp hv), List.getD_eq_getElem _ _ (Finset.mem_range.mp hv)]

lemma vecS_law {β : Type} (s : Sampler β) (S : Finset β) (hs : ∀ h, s.expect h = unifAvg S h) :
    ∀ (K : ℕ) (h : (Fin K → β) → ℝ),
      (vecS K s).expect h = unifAvg (Fintype.piFinset fun _ : Fin K => S) h := by
  intro K
  induction K with
  | zero =>
    intro h
    have : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, true_iff, Finset.mem_singleton]
      funext i; exact i.elim0
    rw [this, unifAvg]
    simp [vecS, Sampler.expect]
  | succ K ih =>
    intro h
    have hE : Fintype.piFinset (fun _ : Fin (K + 1) => S) =
        (S ×ˢ Fintype.piFinset (fun _ : Fin K => S)).map (Fin.consEquiv (fun _ => β)).toEmbedding := by
      have := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (K + 1) => S) (fun _ => True)
      rw [Finset.filter_true_of_mem (fun _ _ => trivial),
        Finset.filter_true_of_mem (fun _ _ => trivial)] at this
      exact this
    simp only [vecS, Sampler.expect_bind, expect_map, ih, hs]
    rw [hE, ← unifAvg_prod S _ (fun p => h (Fin.cons p.1 p.2))]
    simp only [unifAvg, Finset.sum_map, Finset.card_map]
    rfl

theorem main (as : List ℤ) (has : as.Nodup) (Rp K L : ℕ) (hL : 0 < L)
    (hRp : (primeSpaceP Rp).Nonempty) (g : ℕ × (Fin K → as.toFinset → Fin L) → ℝ) :
    (attemptS as Rp K L hL).expect g = unifAvg (attemptSpaceP as.toFinset Rp K L) g := by
  unfold attemptS
  rw [Sampler.expect_bind, primeS_law Rp hRp]
  simp only [expect_map]
  simp only [vecS_law _ _ (partS_law as has L hL) K]
  rw [attemptSpaceP, unifAvg_prod]
  rfl

end RS3_F2b

open RecoveryStorage3SUM.Variant RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Adaptive
  RecoveryStorage3SUM.Param in
theorem solution (as : List ℤ) (has : as.Nodup) (Rp K L : ℕ) (hL : 0 < L)
    (hRp : (primeSpaceP Rp).Nonempty) (g : ℕ × (Fin K → as.toFinset → Fin L) → ℝ) :
    (attemptS as Rp K L hL).expect g = unifAvg (attemptSpaceP as.toFinset Rp K L) g :=
  RS3_F2b.main as has Rp K L hL hRp g
