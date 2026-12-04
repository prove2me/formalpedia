-- Prove2me | solution 1 for DynStrings.Supplement.observation_10_3_ipm_progression
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:57:41.703586+00:00
-- url     : https://prove2.me/submissions/7cd90ee1-6fdc-4fb1-b31d-1f70c85b4fe1

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
import Mathlib.Data.List.PeriodicityLemma

open DynStrings DynStrings.Supplement

private theorem mem_occ_index {X Y : List ℕ} {i : ℕ} (hXY : X.length ≤ Y.length) :
    i ∈ occ X Y ↔ i + X.length ≤ Y.length ∧
      ∀ j < X.length, Y[i + j]? = X[j]? := by
  have hlen : i < Y.length + 1 - X.length ↔ i + X.length ≤ Y.length := by omega
  simp only [occ, Finset.mem_filter, Finset.mem_range, hlen]
  refine and_congr_right fun hb => ?_
  have hf : (frag Y i (i + X.length)).length = X.length := by
    simp [frag]
    omega
  have hget (j : ℕ) (hj : j < X.length) : (frag Y i (i + X.length))[j]? = Y[i + j]? := by
    simp [frag, List.getElem?_take_of_lt, hj, Nat.add_comm]
  constructor
  · intro h j hj
    exact (hget j hj).symm.trans (congrArg (fun w : List ℕ => w[j]?) h)
  · intro h
    apply List.ext_getElem?' 
    intro j hj
    rw [hf, max_self] at hj
    rw [hget j hj, h j hj]

private theorem occurrence_period {X Y : List ℕ} {a b : ℕ} (hXY : X.length ≤ Y.length)
    (ha : a ∈ occ X Y) (hb : b ∈ occ X Y) (hab : a ≤ b) :
    X.HasPeriod (b - a) := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro j hj
  have h₁ := (mem_occ_index hXY).mp ha
  have h₂ := (mem_occ_index hXY).mp hb
  have e : a + (j + (b - a)) = b + j := by omega
  rw [← h₂.2 j (by omega), ← h₁.2 (j + (b - a)) (by omega), e]

private theorem same_mod_getElem {X : List ℕ} {p j k : ℕ} (hp : X.HasPeriod p)
    (hj : j < X.length) (hk : k < X.length) (hmod : j % p = k % p) :
    X[j]? = X[k]? := by
  rw [← hp.getElem?_mod p j X hj, hmod, hp.getElem?_mod p k X hk]

private theorem gap_occurrence {X Y : List ℕ} {a b c g : ℕ} (hXY : X.length ≤ Y.length)
    (ha : a ∈ occ X Y) (hb : b ∈ occ X Y) (hab : a ≤ b)
    (hspan : b - a < X.length) (hac : a ≤ c) (hcb : c ≤ b)
    (hg : X.HasPeriod g) (hdiv : g ∣ b - a) (hdivc : g ∣ c - a) :
    c ∈ occ X Y := by
  have h₁ := (mem_occ_index hXY).mp ha
  have h₂ := (mem_occ_index hXY).mp hb
  refine (mem_occ_index hXY).mpr ⟨by omega, ?_⟩
  intro j hj
  have hjmod : (c - a + j) % g = j % g := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdivc, zero_add, Nat.mod_mod]
  by_cases hc : c + j < a + X.length
  · have e : a + (c - a + j) = c + j := by omega
    rw [← e, h₁.2 _ (by omega)]
    exact same_mod_getElem hg (by omega) hj hjmod
  · have v : b ≤ c + j := by omega
    have e : b + (c + j - b) = c + j := by omega
    have hsum : (c + j - b) + (b - a) = c - a + j := by omega
    have hmod : (c + j - b) % g = j % g := by
      rw [← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod] at hjmod
      exact hjmod
    rw [← e, h₂.2 _ (by omega)]
    exact same_mod_getElem hg (by omega) hj hmod

private theorem starts_progression (X Y : List ℕ) (hshort : Y.length < 2 * X.length) :
    ∃ f d c : ℕ, (occ X Y).card = c ∧
      ∀ i, i ∈ occ X Y ↔ ∃ j < c, i = f + j * d := by
  classical
  let S := occ X Y
  by_cases hS : S.Nonempty
  swap
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    exact ⟨0, 0, 0, by simp [← show S = occ X Y from rfl, hzero], by
      intro i
      change i ∈ S ↔ _
      simp [hzero]⟩
  let a := S.min' hS
  have ha : a ∈ S := S.min'_mem _
  have hmin (i : ℕ) (hi : i ∈ S) : a ≤ i := S.min'_le _ hi
  by_cases hS' : (S.erase a).Nonempty
  swap
  · have he : S = {a} := by
      ext i
      constructor
      · intro hi
        by_contra h
        exact hS' ⟨i, Finset.mem_erase.mpr ⟨by simpa using h, hi⟩⟩
      · rintro hi
        simpa only [Finset.mem_singleton.mp hi] using ha
    refine ⟨a, 0, 1, by change S.card = 1; simp [he], ?_⟩
    intro i
    change i ∈ S ↔ _
    simp [he]
  let b := (S.erase a).min' hS'
  have hb' : b ∈ S.erase a := Finset.min'_mem _ _
  have hb : b ∈ S := (Finset.mem_erase.mp hb').2
  have hab : a < b := lt_of_le_of_ne (hmin b hb) (Finset.mem_erase.mp hb').1.symm
  have hnext (i : ℕ) (hi : i ∈ S) (hi' : a < i) : b ≤ i :=
    Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hi'.ne', hi⟩)
  have hXY : X.length ≤ Y.length := by
    have ht := (Finset.mem_filter.mp ha).1
    rw [Finset.mem_range] at ht
    omega
  let p := b - a
  have hp : 0 < p := by dsimp [p]; omega
  have hper : X.HasPeriod p := occurrence_period hXY ha hb hab.le
  have hspan (i : ℕ) (hi : i ∈ S) : i - a < X.length := by
    have := ((mem_occ_index hXY).mp hi).1
    omega
  have hmultiple (i : ℕ) (hi : i ∈ S) : p ∣ i - a := by
    by_cases hi' : i = a
    · simp [hi']
    have hbi := hnext i hi (lt_of_le_of_ne (hmin i hi) (Ne.symm hi'))
    let q := i - b
    let g := p.gcd q
    have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
    have hgp : g ∣ p := Nat.gcd_dvd_left _ _
    have hlev : p + q - g ≤ X.length := by
      dsimp [p, q]
      have := hspan i hi
      omega
    have hgper : X.HasPeriod g := hper.gcd (occurrence_period hXY hb hi hbi) hlev
    have hgle : g ≤ p := Nat.le_of_dvd hp hgp
    have hge : g = p := by
      by_contra h
      have hglt : g < p := lt_of_le_of_ne hgle h
      have hcb : a + g ≤ b := by dsimp [p] at hglt; omega
      have hd : g ∣ a + g - a := by simpa
      have hocc := gap_occurrence hXY ha hb hab.le (hspan b hb)
        (Nat.le_add_right a g) hcb hgper hgp hd
      have hb' := hnext (a + g) hocc (by omega)
      dsimp [p] at hglt
      omega
    have hq : p ∣ q := hge ▸ Nat.gcd_dvd_right p q
    have he : i - a = p + q := by dsimp [p, q]; omega
    rw [he]
    exact Nat.dvd_add (dvd_refl p) hq
  let z := S.max' hS
  have hz : z ∈ S := S.max'_mem _
  let c := (z - a) / p + 1
  have hend : a + (c - 1) * p = z := by
    have ht := Nat.div_mul_cancel (hmultiple z hz)
    dsimp [c]
    rw [ht]
    exact Nat.add_sub_of_le (hmin z hz)
  have hprog (i : ℕ) : i ∈ S ↔ ∃ j < c, i = a + j * p := by
    constructor
    · intro hi
      have hle : i ≤ z := S.le_max' _ hi
      have hdiv := Nat.div_mul_cancel (hmultiple i hi)
      refine ⟨(i - a) / p, ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hle a))
      · rw [hdiv, Nat.add_sub_of_le (hmin i hi)]
    · rintro ⟨j, hj, rfl⟩
      have hja : j ≤ c - 1 := by omega
      have hjz := Nat.add_le_add_left (Nat.mul_le_mul_right p hja) a
      rw [hend] at hjz
      have hd : p ∣ a + j * p - a := by simp
      exact gap_occurrence hXY ha hz (hmin z hz) (hspan z hz) (by omega) hjz hper (hmultiple z hz) hd
  have hcard : S.card = c := by
    have hmap : S = (Finset.range c).image (fun j => a + j * p) := by
      ext i
      simp only [hprog, Finset.mem_image, Finset.mem_range, eq_comm]
    rw [hmap, Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  exact ⟨a, p, c, hcard, hprog⟩

theorem solution :
    ∀ X Y : List ℕ, Y.length < 2 * X.length →
      ∃ first offset count : ℕ, (occ X Y).card = count ∧
        ∀ i, i ∈ occ X Y ↔ ∃ j < count, i = first + j * offset := by
  exact starts_progression
