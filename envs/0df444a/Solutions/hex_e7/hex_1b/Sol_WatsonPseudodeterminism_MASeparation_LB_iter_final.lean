-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.iter_final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:41.559901+00:00
-- url     : https://prove2.me/submissions/5428d84c-4d43-4d3f-85c7-7f1e925406d9

import Theorems.hex_ca.hex_0a.Thm_WatsonPseudodeterminism_MASeparation_LB_boost
import Theorems.hex_eb.hex_c6.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_pos

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace FINALIterFinal

theorem gadgetLength_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ gadgetLength n := by
  unfold gadgetLength
  have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  omega

theorem rightWeight_flip_pos {n : ℕ} (z : Fin n → Bool) (hz : rightWeight z = 0) (j : Fin n)
    (hj : n / 2 ≤ j.val) : 0 < rightWeight (flipSet z {j}) := by
  unfold rightWeight at *
  have hzj : z j = false := by
    by_contra hc
    have : j ∈ Finset.univ.filter (fun i : Fin n => n / 2 ≤ i.val ∧ z i = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, by simpa using hc⟩
    rw [Finset.card_eq_zero] at hz
    simp [hz] at this
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp [flipSet, hj, hzj]

end FINALIterFinal

open FINALIterFinal in
theorem solution (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hsound : ∀ x y, liftedFn (r * r) x y = some false → F' x y = false)
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (hleft : (leftWeight z : ℝ) ≤ ((r * r : ℕ) : ℝ) / 6) : False := by
  classical
  have hinv' := hinv
  obtain ⟨hright, _, hagree, _, hdens, _, _⟩ := hinv'
  have hnpos : (0 : ℝ) < ((r * r : ℕ) : ℝ) := by
    have : 0 < r * r := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  -- outer function value on z
  have hout : outerFn (r * r) z = some false := by
    unfold outerFn
    have h1 : ¬ ((leftWeight z : ℝ) = ((r * r : ℕ) : ℝ) / 2 ∨ 0 < rightWeight z) := by
      rintro (h | h)
      · linarith
      · omega
    rw [if_neg h1, if_pos ⟨hleft, hright⟩]
  -- sets
  set T1 := slice R z with hT1
  set T2 := multiSlice R (flipJ z s) with hT2
  have hV1 : (↑T1 : Set _) ⊆ ValidSet (r * r) := by
    intro p hp
    simp only [hT1, slice, Finset.coe_filter, Set.mem_ofPred_eq] at hp
    show liftedFn (r * r) p.1 p.2 ≠ none
    unfold liftedFn
    rw [hp.2, hout]; simp
  have hV2 : (↑T2 : Set _) ⊆ ValidSet (r * r) := by
    intro p hp
    simp only [hT2, multiSlice, flipJ, rightFree, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨_, j, ⟨hj, _⟩, hjz⟩ := hp
    show liftedFn (r * r) p.1 p.2 ≠ none
    unfold liftedFn outerFn
    rw [← hjz]
    have := rightWeight_flip_pos z hright j hj
    rw [if_pos (Or.inr this)]; simp
  obtain ⟨P, hPd, he1, he2⟩ := hA T1 T2 hV1 hV2
  have hb := boost r d hr hreven hd1 hd2 F' t z s R k hinv P hPd (by
    have : (2 : ℝ) * 0.01 = 0.02 := by norm_num
    rw [this] at he2; exact he2)
  -- accepted points of R_z are errors
  have hsub : T1.filter (fun p => P.eval p.1 p.2 = true) ⊆
      T1.filter (fun p => P.eval p.1 p.2 ≠ F' p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hpz : gadgetPower p.1 p.2 = z := by
      simp only [hT1, slice, Finset.mem_filter] at hp; exact hp.1.2
    have hF : F' p.1 p.2 = false := hsound _ _ (by unfold liftedFn; rw [hpz, hout])
    rw [hp.2, hF]; simp
  have hc : ((T1.filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) ≤ errCount P F' T1 := by
    unfold errCount; exact_mod_cast Finset.card_le_card hsub
  have hzero : ((T1.card : ℕ) : ℝ) ≤ 0 := by nlinarith
  have hpos := card_slice_struct_pos (gadgetLength (r * r)) (r * r)
    (gadgetLength_pos _ (by nlinarith)) s z hagree
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) < ((slice s.rectangle z).card : ℝ) := by exact_mod_cast hpos
  have : (0 : ℝ) < (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) := mul_pos h2 h3
  linarith
