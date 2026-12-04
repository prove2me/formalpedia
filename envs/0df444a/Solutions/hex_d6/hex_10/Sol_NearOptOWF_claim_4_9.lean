-- Prove2me | solution 1 for NearOptOWF.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:24:57.693467+00:00
-- url     : https://prove2.me/submissions/2de0a81d-b96f-464e-9b70-67391b63e34d

import Mathlib
import Definitions.hex_21.hex_49.Def_LaconicBarrier_MCircuit
import Definitions.hex_3b.hex_d4.Def_KarpLiptonOM_Circuit_eval
import Definitions.hex_99.hex_37.Def_LaconicBarrier_coinAvg
import Definitions.hex_5f.hex_ea.Def_HybridXorLift_tvDist
import Definitions.hex_e3.hex_94.Def_NearOptOWF_idealDist

section
namespace NearOptOWF
open LaconicBarrier

namespace Dev.Claims

lemma take_ofFn {N r : ℕ} (hr : r ≤ N) (z : Fin N → Bool) :
    (List.ofFn z).take r = List.ofFn (fun i : Fin r => z (Fin.castLE hr i)) := by
  apply List.ext_getElem
  · simp [hr]
  · intro i h1 h2
    simp

open Classical in
lemma event_le {X : Type} [Fintype X] (p q : X → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (A : X → Prop) :
    (∑ x, if A x then p x else 0) ≤ (∑ x, if A x then q x else 0) + HybridXorLift.tvDist p q := by
  unfold HybridXorLift.tvDist
  have key : ∀ x, 2 * ((if A x then p x else 0) - (if A x then q x else 0)) ≤
      |p x - q x| + (p x - q x) := by
    intro x
    split_ifs
    · linarith [le_abs_self (p x - q x)]
    · linarith [neg_le_abs (p x - q x)]
  have := Finset.sum_le_sum (s := Finset.univ) (fun x _ => key x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hp, hq] at this
  linarith

lemma coinAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ r, f r ≤ g r) :
    coinAvg m f ≤ coinAvg m g := by
  unfold coinAvg
  gcongr with r
  exact h r

lemma coinAvg_const (m : ℕ) (c : ℝ) : coinAvg m (fun _ => c) = c := by
  simp [coinAvg, Finset.card_univ]

lemma coinAvg_add (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    coinAvg m (fun r => f r + g r) = coinAvg m f + coinAvg m g := by
  simp [coinAvg, Finset.sum_add_distrib, add_div]

end Dev.Claims

open Dev.Claims

theorem chk_claim_4_9 (N m r a : ℕ) (hr : r ≤ N) (φ : KarpLiptonOM.Circuit r)
    (hφ : ∃ u : Fin r → Bool, φ.eval (List.ofFn u) = true)
    (Gs : (Fin a → Bool) → MCircuit N) (P : (Fin a → Bool) → (Fin m → Bool) → MCircuit N)
    (hP : ∀ (k : Fin a → Bool) (y : Fin m → Bool) (x : Fin N → Bool),
      (P k y).eval (List.ofFn x) =
        if φ.eval ((List.ofFn x).take r) = true then List.ofFn y else (Gs k).eval (List.ofFn x))
    (D : MCircuit N → List Bool → Option (Fin N → Bool) → ℝ)
    (hD0 : ∀ g y o, 0 ≤ D g y o) (hD1 : ∀ g y, ∑ o, D g y o = 1)
    (η : ℝ)
    (hη : ∀ k y, HybridXorLift.tvDist (D (P k y) (List.ofFn y))
      (idealDist (P k y) (List.ofFn y) (D (P k y) (List.ofFn y) none)) ≤ η) :
    (coinAvg a fun k => coinAvg m fun y => ∑ z : Fin N → Bool,
      if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
        D (P k y) (List.ofFn y) (some z) else 0) ≤ (2 : ℝ) ^ ((r : ℝ) - m) + η ∧
    ∀ (n : ℕ) (δ : ℝ), r = ⌈(n : ℝ) ^ δ⌉₊ →
      η ≤ (2 : ℝ) ^ ((n : ℝ) ^ (2 * δ) - m) / 2 - (2 : ℝ) ^ ((r : ℝ) - m) →
      (coinAvg a fun k => coinAvg m fun y => ∑ z : Fin N → Bool,
      if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
        D (P k y) (List.ofFn y) (some z) else 0) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (2 * δ) - m) / 2 := by
  have main : (coinAvg a fun k => coinAvg m fun y => ∑ z : Fin N → Bool,
      if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
        D (P k y) (List.ofFn y) (some z) else 0) ≤ (2 : ℝ) ^ ((r : ℝ) - m) + η := by
    classical
    obtain ⟨u, hu⟩ := hφ
    set W : Finset (Fin N → Bool) :=
      Finset.univ.filter (fun z => φ.eval ((List.ofFn z).take r) = true) with hW
    -- the planted set is large
    have hWcard : 2 ^ (N - r) ≤ W.card := by
      let ext : (Fin (N - r) → Bool) → (Fin N → Bool) := fun v i =>
        if h : (i : ℕ) < r then u ⟨i, h⟩ else v ⟨(i : ℕ) - r, by omega⟩
      have hinj : Function.Injective ext := by
        intro v w h
        funext j
        have := congrFun h ⟨r + j, by omega⟩
        simpa [ext] using this
      have hsub : Finset.univ.image ext ⊆ W := by
        intro z hz
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
        rw [hW, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [take_ofFn hr]
        have : (fun i : Fin r => ext v (Fin.castLE hr i)) = u := by
          funext i
          simp [ext, i.isLt]
        rw [this]; exact hu
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin] at this
    -- original pre-images
    set E : (Fin a → Bool) → (Fin m → Bool) → Finset (Fin N → Bool) := fun k y =>
      Finset.univ.filter (fun z => (Gs k).eval (List.ofFn z) = List.ofFn y) with hE
    have hEsum : ∀ k, ∑ y, (E k y).card ≤ 2 ^ N := by
      intro k
      have hd : ∀ y ∈ (Finset.univ : Finset (Fin m → Bool)),
          ∀ y' ∈ (Finset.univ : Finset (Fin m → Bool)), y ≠ y' → Disjoint (E k y) (E k y') := by
        intro y _ y' _ hne
        rw [Finset.disjoint_left]
        intro z hz hz'
        simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        exact hne (List.ofFn_injective (hz.symm.trans hz'))
      rw [← Finset.card_biUnion hd]
      refine le_trans (Finset.card_le_univ _) ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have step : ∀ k y, (∑ z : Fin N → Bool,
        if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
          D (P k y) (List.ofFn y) (some z) else 0) ≤
        ((E k y).card : ℝ) / 2 ^ (N - r) + η := by
      intro k y
      set pre : Finset (Fin N → Bool) :=
        Finset.univ.filter (fun z => (P k y).eval (List.ofFn z) = List.ofFn y) with hpre
      have hWpre : W ⊆ pre := by
        intro z hz
        rw [hW, Finset.mem_filter] at hz
        rw [hpre, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hP, if_pos hz.2]
      have hprecard : 2 ^ (N - r) ≤ pre.card := le_trans hWcard (Finset.card_le_card hWpre)
      have hprepos : 0 < pre.card := lt_of_lt_of_le (by positivity) hprecard
      set pb := D (P k y) (List.ofFn y) none with hpb
      have hpb0 : 0 ≤ pb := hD0 _ _ _
      have hpb1 : pb ≤ 1 := by
        have h1 := hD1 (P k y) (List.ofFn y)
        rw [← h1]
        exact Finset.single_le_sum (fun o _ => hD0 _ _ o) (Finset.mem_univ none)
      have hq : ∑ o, idealDist (P k y) (List.ofFn y) pb o = 1 := by
        rw [Fintype.sum_option]
        simp only [idealDist]
        rw [← Finset.sum_filter, Finset.sum_const, ← hpre, nsmul_eq_mul]
        have : (pre.card : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have h := event_le (D (P k y) (List.ofFn y)) (idealDist (P k y) (List.ofFn y) pb)
        (hD1 _ _) hq
        (fun o => ∃ z, o = some z ∧ (P k y).eval (List.ofFn z) = List.ofFn y ∧
          φ.eval ((List.ofFn z).take r) = false)
      simp only [Fintype.sum_option, reduceCtorEq, false_and, exists_false, if_false, zero_add,
        Option.some.injEq, exists_eq_left'] at h
      refine le_trans h (add_le_add ?_ (hη k y))
      have hle : ∀ z : Fin N → Bool,
          (if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false
            then idealDist (P k y) (List.ofFn y) pb (some z) else 0) ≤
          if z ∈ E k y then (1 : ℝ) / 2 ^ (N - r) else 0 := by
        intro z
        by_cases hz : (P k y).eval (List.ofFn z) = List.ofFn y ∧
            φ.eval ((List.ofFn z).take r) = false
        · have hzE : z ∈ E k y := by
            rw [hE]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hz.1
            rwa [hP, hz.2, if_neg (by simp)] at this
          rw [if_pos hz, if_pos hzE]
          simp only [idealDist, if_pos hz.1, ← hpre]
          have h2 : ((2 : ℝ) ^ (N - r)) ≤ (pre.card : ℝ) := by exact_mod_cast hprecard
          exact div_le_div₀ zero_le_one (by linarith) (by positivity) h2
        · rw [if_neg hz]
          split_ifs <;> positivity
      refine le_trans (Finset.sum_le_sum (fun z _ => hle z)) ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hk : ∀ k, (coinAvg m fun y => ∑ z : Fin N → Bool,
        if (P k y).eval (List.ofFn z) = List.ofFn y ∧ φ.eval ((List.ofFn z).take r) = false then
          D (P k y) (List.ofFn y) (some z) else 0) ≤ (2 : ℝ) ^ ((r : ℝ) - m) + η := by
      intro k
      refine le_trans (coinAvg_mono (fun y => step k y)) ?_
      rw [coinAvg_add, coinAvg_const]
      refine add_le_add ?_ le_rfl
      have e : (2 : ℝ) ^ ((r : ℝ) - m) = 2 ^ r / 2 ^ m := by
        rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
      rw [e]
      unfold coinAvg
      rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity),
        div_le_iff₀ (by positivity), ← pow_add]
      have : r + (N - r) = N := by omega
      rw [this]
      exact_mod_cast hEsum k
    have := coinAvg_mono (m := a) hk
    rwa [coinAvg_const] at this
  refine ⟨main, fun n δ _ hη' => ?_⟩
  linarith [main]

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_claim_4_9 := @NearOptOWF.chk_claim_4_9
