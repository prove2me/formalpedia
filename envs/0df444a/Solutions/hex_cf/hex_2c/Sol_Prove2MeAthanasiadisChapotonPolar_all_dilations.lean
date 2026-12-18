-- Prove2me | solution 1 for Prove2MeAthanasiadisChapotonPolar.all_dilations
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:32:38.988993+00:00
-- url     : https://prove2.me/submissions/0875d80a-5ec7-417b-b76f-36a907e92647

import Definitions.hex_07.hex_d8.Def_Prove2MeAthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar
open scoped BigOperators

/- The gauge and transfer coordinates follow sections 1–3 of the written proof:
https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/PROOF.md
We work on the preorder itself and compare the two height bounds by induction. -/
namespace PolarTransfer

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private def peak (p : V → Prop) (x : V → ℤ) : ℤ :=
  (insert 0 ((Finset.univ.filter p).image x)).max' (Finset.insert_nonempty _ _)

private lemma peak_nonneg (p : V → Prop) (x : V → ℤ) : 0 ≤ peak p x :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private lemma le_peak {p : V → Prop} (x : V → ℤ) {i : V} (hi : p i) : x i ≤ peak p x :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))

private lemma peak_cases (p : V → Prop) (x : V → ℤ) :
    peak p x = 0 ∨ ∃ i, p i ∧ peak p x = x i := by
  have h : peak p x ∈ insert 0 ((Finset.univ.filter p).image x) := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact Or.inr ⟨i, (Finset.mem_filter.mp hi).2, he.symm⟩

private lemma peak_le {p : V → Prop} {x : V → ℤ} {b : ℤ} (hb : 0 ≤ b)
    (h : ∀ i, p i → x i ≤ b) : peak p x ≤ b := by
  rcases peak_cases p x with e | ⟨i, hi, e⟩
  · exact e.trans_le hb
  · exact e.trans_le (h i hi)

private def height (r : V → V → Prop) (x : V → ℤ) (i : V) := peak (r i) x

private def deficit (r : V → V → Prop) (x : V → ℤ) : ℤ := ∑ i, (height r x i - x i)

private def Fits (r : V → V → Prop) (m : ℕ) (x : V → ℤ) : Prop :=
  deficit r x ≤ m ∧ ∀ i, height r x i + deficit r x ≤ m

private lemma majorant (r : V → V → Prop) :
    polar r ⊆ {z | ∃ (w : V → ℝ) (t : ℝ), 0 ≤ t ∧ (∀ i, 0 ≤ w i) ∧
      (∀ i j, r i j → w j ≤ w i) ∧ (∀ i, z i ≤ w i) ∧ (∀ i, w i ≤ t) ∧
      t + ∑ i, (w i - z i) ≤ 1} := by
  refine convexHull_min ?_ ?_
  · rintro z (⟨i, rfl⟩ | ⟨I, hI, rfl⟩)
    · refine ⟨0, 0, le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, ?_, fun _ => le_rfl, ?_⟩
      · intro j
        by_cases hj : j = i <;> simp [indicator, hj]
      · simp [indicator]
    · refine ⟨indicator I, 1, zero_le_one, ?_, ?_, fun _ => le_rfl, ?_, by simp⟩
      · intro i
        by_cases hi : i ∈ I <;> simp [indicator, hi]
      · intro i j hij
        by_cases hj : j ∈ I
        · simp [indicator, hj, hI i j hij hj]
        · by_cases hi : i ∈ I <;> simp [indicator, hj, hi]
      · intro i
        by_cases hi : i ∈ I <;> simp [indicator, hi]
  · rintro z ⟨w, t, ht, hw, hanti, hz, hwt, hsum⟩ z' ⟨v, s, hs, hv, hanti', hz', hvs, hsum'⟩
      a b ha hb hab
    have mix {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') : a * u + b * v ≤ a * u' + b * v' :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    refine ⟨fun i => a * w i + b * v i, a * t + b * s, add_nonneg (mul_nonneg ha ht)
      (mul_nonneg hb hs), fun i => add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hv i)),
      fun i j h => mix (hanti i j h) (hanti' i j h), fun i => mix (hz i) (hz' i),
      fun i => mix (hwt i) (hvs i), ?_⟩
    calc
      _ = a * (t + ∑ i, (w i - z i)) + b * (s + ∑ i, (v i - z' i)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
        rw [add_add_add_comm (a * t) (∑ i, a * (w i - z i)) (b * s), ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ a * 1 + b * 1 := mix hsum hsum'
      _ = 1 := by simpa using hab

private lemma fits_of_mem {r : V → V → Prop} {x : V → ℤ} {m : ℕ}
    (hx : x ∈ latticePoints r m) : Fits r m x := by
  obtain ⟨z, hz, he⟩ := hx
  obtain ⟨w, t, ht, hw, hanti, hzw, hwt, hsum⟩ := majorant r hz
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hcast (i : V) : (m : ℝ) * z i = x i := congrFun he i
  have hle (i : V) : (height r x i : ℝ) ≤ m * w i := by
    unfold height
    rcases peak_cases (r i) x with e | ⟨j, hij, e⟩
    · rw [e, Int.cast_zero]
      exact mul_nonneg hm (hw i)
    · rw [e, ← hcast j]
      exact mul_le_mul_of_nonneg_left ((hzw j).trans (hanti i j hij)) hm
  have hd : (deficit r x : ℝ) ≤ m * ∑ i, (w i - z i) := by
    unfold deficit
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_le_sum
    intro i _
    rw [mul_sub, hcast]
    exact sub_le_sub (hle i) le_rfl
  have hbound := mul_le_mul_of_nonneg_left hsum hm
  rw [mul_add, mul_one] at hbound
  constructor
  · have h : (deficit r x : ℝ) ≤ m := hd.trans ((le_add_of_nonneg_left (mul_nonneg hm ht)).trans hbound)
    exact_mod_cast h
  · intro i
    have h := (add_le_add ((hle i).trans (mul_le_mul_of_nonneg_left (hwt i) hm)) hd).trans hbound
    exact_mod_cast h

private lemma finite_lattice {r : V → V → Prop} (hr : ∀ i, r i i) (m : ℕ) :
    (latticePoints r m).Finite := by
  refine (Set.Finite.pi' (t := fun _ : V => Set.Icc (-(m : ℤ)) (m : ℤ))
    (fun _ => Set.finite_Icc _ _)).subset ?_
  intro x hx i
  obtain ⟨hd, hb⟩ := fits_of_mem hx
  have hp (j : V) : 0 ≤ height r x j - x j := sub_nonneg.mpr (le_peak x (hr j))
  have hi : height r x i - x i ≤ deficit r x :=
    Finset.single_le_sum (f := fun j => height r x j - x j) (fun j _ => hp j) (Finset.mem_univ i)
  have h0 : 0 ≤ height r x i := peak_nonneg _ _
  specialize hb i
  specialize hp i
  exact ⟨by omega, by omega⟩

omit [Fintype V] in
private lemma sum_polar {ι : Type*} (r : V → V → Prop) (s : Finset ι)
    (c : ι → ℝ) (v : ι → V → ℝ) (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, v i ∈ polar r) :
    ∃ z ∈ polar r, (∑ i ∈ s, c i) • z = ∑ i ∈ s, c i • v i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨indicator ∅, subset_convexHull ℝ _ (Or.inr ⟨∅, ?_, rfl⟩), by simp⟩
    intro i j _ hj
    exact False.elim hj
  | @insert i s hi ih =>
    obtain ⟨z, hz, he⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← he]
    have hconv : Convex ℝ (polar r) := convex_convexHull _ _
    exact hconv.exists_mem_add_smul_eq (hv i) hz (hc i) (Finset.sum_nonneg fun j _ => hc j)

private lemma height_anti {r : V → V → Prop}
    (ht : ∀ i j k, r i j → r j k → r i k) (x : V → ℤ) {i j : V} (h : r i j) :
    height r x j ≤ height r x i :=
  peak_le (peak_nonneg _ _) fun k hk => le_peak x (ht i j k h hk)

-- Each positive integer layer is an ideal. Empty layers account for any unused weight.
private lemma mem_of_fits {r : V → V → Prop} (hr : ∀ i, r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) {x : V → ℤ} {m : ℕ} (hx : Fits r m x) :
    x ∈ latticePoints r m := by
  let n := ((m : ℤ) - deficit r x).toNat
  have hn : (n : ℤ) = m - deficit r x := Int.toNat_of_nonneg (sub_nonneg.mpr hx.1)
  let I (k : ℕ) : Set V := {i | k < (height r x i).toNat}
  have hI (k : ℕ) : indicator (I k) ∈ polar r := by
    refine subset_convexHull ℝ _ (Or.inr ⟨I k, ?_, rfl⟩)
    intro i j hij hj
    exact lt_of_lt_of_le hj (Int.toNat_le_toNat (height_anti ht x hij))
  obtain ⟨z, hz, ez⟩ := sum_polar r (Finset.range n) (fun _ => 1)
    (fun k => indicator (I k)) (fun _ => zero_le_one) hI
  simp only [Finset.sum_const, Finset.card_range, nsmul_one, one_smul] at ez
  have layer (i : V) : ((n : ℝ) • z) i = (height r x i : ℝ) := by
    have hi : 0 ≤ height r x i := peak_nonneg _ _
    have hb := hx.2 i
    have e : (Finset.range n).filter (fun k => k < (height r x i).toNat) =
        Finset.range (height r x i).toNat := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [ez, Finset.sum_apply]
    trans ∑ k ∈ Finset.range n, if k < (height r x i).toNat then (1 : ℝ) else 0
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : k < (height r x i).toNat <;> simp [indicator, I, h] <;> omega
    rw [Finset.sum_boole (fun k => k < (height r x i).toNat), e, Finset.card_range]
    exact_mod_cast Int.toNat_of_nonneg hi
  let d (i : V) : ℝ := ((height r x i - x i : ℤ) : ℝ)
  have hd (i : V) : 0 ≤ d i := by
    have hi : 0 ≤ height r x i - x i := sub_nonneg.mpr (le_peak x (hr i))
    exact Int.cast_nonneg hi
  obtain ⟨w, hw, ew⟩ := sum_polar r Finset.univ d (fun i => -indicator {i}) hd
    (fun i => subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩))
  have hd_sum : (∑ i, d i) = (deficit r x : ℝ) := by simp [d, deficit]
  have htotal : (n : ℝ) + ∑ i, d i = m := by
    rw [hd_sum]
    exact_mod_cast (show (n : ℤ) + deficit r x = m by omega)
  have hconv : Convex ℝ (polar r) := convex_convexHull _ _
  obtain ⟨y, hy, ey⟩ := hconv.exists_mem_add_smul_eq hz hw (Nat.cast_nonneg (α := ℝ) n)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hd i)
  rw [htotal, ew] at ey
  refine ⟨y, hy, ey.trans ?_⟩
  funext i
  rw [Pi.add_apply, layer]
  simp [Finset.sum_apply, indicator, d, intCast, mul_ite]

private def above (r : V → V → Prop) (i j : V) := r i j ∧ ¬ r j i

private def upper (r : V → V → Prop) (x : V → ℤ) (i : V) := peak (above r i) x

private def transfer (r : V → V → Prop) (x : V → ℤ) (i : V) := x i - upper r x i

private lemma peak_congr {p : V → Prop} {x y : V → ℤ} (h : ∀ j, p j → x j = y j) :
    peak p x = peak p y := by
  apply le_antisymm
  · exact peak_le (peak_nonneg _ _) fun j hj => (h j hj).trans_le (le_peak y hj)
  · exact peak_le (peak_nonneg _ _) fun j hj => (h j hj).symm.trans_le (le_peak x hj)

omit [Fintype V] in
private lemma reverse_trans {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k) :
    ∀ i j k, flip r i j → flip r j k → flip r i k :=
  fun i j k h h' => ht k j i h' h

private lemma wfAbove {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k) :
    WellFounded (fun j i => above r i j) := by
  let : Std.Irrefl (fun j i => above r i j) := ⟨fun _ h => h.2 h.1⟩
  let : IsTrans V (fun j i => above r i j) :=
    ⟨fun a b c h g => ⟨ht c b a g.1 h.1, fun hac => h.2 (ht a c b hac g.1)⟩⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

-- Strict successors are already known when reconstructing a coordinate.
private lemma transfer_bijective {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k) :
    Function.Bijective (transfer r) := by
  constructor
  · intro x y h
    funext i
    apply (wfAbove ht).induction i
    intro j ih
    have e : upper r x j = upper r y j := peak_congr ih
    have hj := congrFun h j
    unfold transfer at hj
    omega
  · intro u
    let step (i : V) (g : ∀ j, above r i j → ℤ) :=
      u i + peak (above r i) (fun j => if h : above r i j then g j h else 0)
    let x : V → ℤ := (wfAbove ht).fix (C := fun _ => ℤ) step
    refine ⟨x, ?_⟩
    funext i
    have eq : x i = step i (fun j _ => x j) := WellFounded.fix_eq _ _ _
    have he : peak (above r i) (fun j => if _h : above r i j then x j else 0) =
        upper r x i := peak_congr fun j hj => dif_pos hj
    change x i = u i + peak (above r i) (fun j => if _h : above r i j then x j else 0) at eq
    rw [he] at eq
    exact sub_eq_iff_eq_add.mpr eq

private lemma upper_anti {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k)
    (x : V → ℤ) {i j : V} (h : r i j) : upper r x j ≤ upper r x i :=
  peak_le (peak_nonneg _ _) fun k hk =>
    le_peak x ⟨ht i j k h hk.1, fun hki => hk.2 (ht k i j hki h)⟩

private lemma height_le_upper {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k)
    (x : V → ℤ) {i j : V} (h : above r i j) : height r x j ≤ upper r x i :=
  peak_le (peak_nonneg _ _) fun k hk =>
    le_peak x ⟨ht i j k h.1 hk, fun hki => h.2 (ht j k i hk hki)⟩

-- The height increment is the positive maximum of the transferred coordinates in one class.
private lemma increment {r : V → V → Prop} (ht : ∀ i j k, r i j → r j k → r i k)
    (x : V → ℤ) (i : V) : height r x i - upper r x i =
      peak (fun j => r i j ∧ r j i) (transfer r x) := by
  apply le_antisymm
  · rw [sub_le_iff_le_add]
    apply peak_le (add_nonneg (peak_nonneg _ _) (peak_nonneg _ _))
    intro j hij
    by_cases hji : r j i
    · have h := le_peak (p := fun j => r i j ∧ r j i) (transfer r x) (i := j) ⟨hij, hji⟩
      unfold transfer at h
      exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (upper_anti ht x hij))
    · have h : x j ≤ upper r x i := le_peak x ⟨hij, hji⟩
      exact h.trans (le_add_of_nonneg_left (peak_nonneg _ _))
  · have hu : upper r x i ≤ height r x i :=
      peak_le (peak_nonneg _ _) fun _ h => le_peak x h.1
    apply peak_le (sub_nonneg.mpr hu)
    intro j hj
    exact sub_le_sub (le_peak x hj.1) (upper_anti ht x hj.2)

private lemma image_subset {r : V → V → Prop} (hr : ∀ i, r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) (m : ℕ) :
    transfer r '' latticePoints r m ⊆ transfer (flip r) '' latticePoints (flip r) m := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := (transfer_bijective (reverse_trans ht)).2 (transfer r x)
  refine ⟨y, mem_of_fits (r := flip r) hr (reverse_trans ht) ?_, hy⟩
  have inc (i : V) : height (flip r) y i - upper (flip r) y i = height r x i - upper r x i := by
    rw [increment (reverse_trans ht), increment ht, hy]
    have e : (fun j => flip r i j ∧ flip r j i) = (fun j => r i j ∧ r j i) := by
      funext j
      exact propext and_comm
    rw [e]
  have hd : deficit (flip r) y = deficit r x := by
    apply Finset.sum_congr rfl
    intro i _
    have e := congrFun hy i
    unfold transfer at e
    have := inc i
    omega
  obtain ⟨hdx, hb⟩ := fits_of_mem hx
  unfold Fits
  rw [hd]
  refine ⟨hdx, ?_⟩
  -- For a predecessor j of i the original upper bound at j includes the height at i.
  have cross (i : V) : upper (flip r) y i ≤ (m : ℤ) - deficit r x - height r x i := by
    apply (wfAbove (reverse_trans ht)).induction i
    intro k ih
    have hk := hb k
    apply peak_le (by omega)
    intro j hj
    have hj' := ih j hj
    have ha := height_le_upper ht x (i := j) (j := k) hj
    have hyj : y j ≤ height (flip r) y j := le_peak y (hr j)
    have := inc j
    omega
  intro i
  have := cross i
  have hi := inc i
  have hu : 0 ≤ upper r x i := peak_nonneg _ _
  omega

end
end PolarTransfer

open PolarTransfer

theorem solution {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) (m : ℕ) :
    (latticePoints r m).Finite ∧ (latticePoints (flip r) m).Finite ∧
      (latticePoints r m).ncard = (latticePoints (flip r) m).ncard := by
  have hr : ∀ u, flip r u u := _href
  have ht := reverse_trans _htrans
  refine ⟨finite_lattice _href m, finite_lattice hr m, ?_⟩
  have he := Set.Subset.antisymm (image_subset _href _htrans m) (image_subset hr ht m)
  rw [← Set.ncard_image_of_injective _ (transfer_bijective _htrans).1, he,
    Set.ncard_image_of_injective _ (transfer_bijective ht).1]
