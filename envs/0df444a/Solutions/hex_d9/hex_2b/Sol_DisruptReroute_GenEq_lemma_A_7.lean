-- Prove2me | solution 1 for DisruptReroute.GenEq.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:35:58.592662+00:00
-- url     : https://prove2.me/submissions/2921fe5e-6d33-4e5c-af0e-27d402340b65

import Mathlib
import Definitions.hex_8d.hex_2e.Def_DisruptReroute_GenEq_Model

open DisruptReroute.GenEq

/-- The market total of a nonnegative capacity vector is its full sum. -/
private theorem A7_marketTotal_eq_sum {N : ℕ} (cap : Fin N → ℝ) (hcap : ∀ i, 0 ≤ cap i) :
    marketTotal cap = ∑ i : Fin N, cap i := by
  unfold marketTotal active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < cap i
  · rw [if_pos hi]
  · rw [if_neg hi]
    exact le_antisymm (hcap i) (not_lt.mp hi)

/-- The undelivered orders of a feasible profile are nonnegative. -/
private theorem A7_rbar_nonneg {N M : ℕ} {net : Network N M} {Γ : Matrix N M}
    (hΓ : InBounds net Γ) (m : Fin M) (i : Fin N) : 0 ≤ rbar Γ m i :=
  Finset.sum_nonneg (fun j _ => (hΓ m i j).1)

/-- The undelivered orders are monotone in the profile. -/
private theorem A7_rbar_mono {N M : ℕ} {ΓA ΓB : Matrix N M} (hΓ : ΓA ≤ ΓB)
    (m : Fin M) (i : Fin N) : rbar ΓA m i ≤ rbar ΓB m i :=
  Finset.sum_le_sum (fun j _ => hΓ m i j)

/-- The unserved demand in excess of inventory is nonnegative. -/
private theorem A7_sbar_nonneg {N M : ℕ} (net : Network N M) (Δ : Matrix N M)
    (m : Fin M) (i : Fin N) : 0 ≤ sbar net Δ m i :=
  le_max_left _ _

/-- The unserved demand in excess of inventory is monotone in the profile. -/
private theorem A7_sbar_mono {N M : ℕ} (net : Network N M) {ΔA ΔB : Matrix N M}
    (hΔ : ΔA ≤ ΔB) (m : Fin M) (i : Fin N) : sbar net ΔA m i ≤ sbar net ΔB m i :=
  max_le_max le_rfl (sub_le_sub_right (Finset.sum_le_sum (fun j _ => hΔ m j i)) _)

/-- For a feasible profile, the rerouting market total lies in `[0, totalOrders]`. -/
private theorem A7_marketTotal_rbar_mem {N M : ℕ} {net : Network N M} {Γ : Matrix N M}
    (hΓ : InBounds net Γ) (m : Fin M) :
    marketTotal (rbar Γ m) ∈ Set.Icc 0 (totalOrders net m) := by
  rw [A7_marketTotal_eq_sum _ (A7_rbar_nonneg hΓ m)]
  exact ⟨Finset.sum_nonneg (fun k _ => A7_rbar_nonneg hΓ m k),
    Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun j _ => (hΓ m k j).2))⟩

/-- The rerouting market total is monotone on feasible profiles. -/
private theorem A7_marketTotal_rbar_mono {N M : ℕ} {net : Network N M} {ΓA ΓB : Matrix N M}
    (hΓA : InBounds net ΓA) (hΓB : InBounds net ΓB) (hΓ : ΓA ≤ ΓB) (m : Fin M) :
    marketTotal (rbar ΓA m) ≤ marketTotal (rbar ΓB m) := by
  rw [A7_marketTotal_eq_sum _ (A7_rbar_nonneg hΓA m),
    A7_marketTotal_eq_sum _ (A7_rbar_nonneg hΓB m)]
  exact Finset.sum_le_sum (fun k _ => A7_rbar_mono hΓ m k)

/-- For a feasible profile, the switching market total lies in `[0, totalOrders]`. -/
private theorem A7_marketTotal_sbar_mem {N M : ℕ} {net : Network N M} {Δ : Matrix N M}
    (hθ : ∀ m i, 0 ≤ net.θ m i) (hΔ : InBounds net Δ) (m : Fin M) :
    marketTotal (sbar net Δ m) ∈ Set.Icc 0 (totalOrders net m) := by
  have hle : ∀ k, sbar net Δ m k ≤ ∑ j, net.o m j k := fun k =>
    max_le (Finset.sum_nonneg (fun j _ => (hΔ m j k).1.trans (hΔ m j k).2))
      ((sub_le_self _ (hθ m k)).trans (Finset.sum_le_sum (fun j _ => (hΔ m j k).2)))
  have hupper : ∑ k, sbar net Δ m k ≤ totalOrders net m := by
    unfold totalOrders
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun k _ => hle k)
  rw [A7_marketTotal_eq_sum _ (A7_sbar_nonneg net Δ m)]
  exact ⟨Finset.sum_nonneg (fun k _ => A7_sbar_nonneg net Δ m k), hupper⟩

/-- The switching market total is monotone in the profile. -/
private theorem A7_marketTotal_sbar_mono {N M : ℕ} (net : Network N M) {ΔA ΔB : Matrix N M}
    (hΔ : ΔA ≤ ΔB) (m : Fin M) :
    marketTotal (sbar net ΔA m) ≤ marketTotal (sbar net ΔB m) := by
  rw [A7_marketTotal_eq_sum _ (A7_sbar_nonneg net ΔA m),
    A7_marketTotal_eq_sum _ (A7_sbar_nonneg net ΔB m)]
  exact Finset.sum_le_sum (fun k _ => A7_sbar_mono net hΔ m k)

/-- Let `d` be strictly antitone on its positivity set and let `dInv` be a right inverse of
`d` on `[0, D]` with values in `[0, p]` and `dInv 0 = p`. Then `dInv` is antitone on
`[0, D]`. -/
private theorem A7_inverse_antitoneOn {d dInv : ℝ → ℝ} {p D : ℝ}
    (hanti : StrictAntiOn d {x | 0 < d x})
    (hinv : ∀ x ∈ Set.Icc 0 D, dInv x ∈ Set.Icc 0 p ∧ d (dInv x) = x)
    (h0 : dInv 0 = p) : AntitoneOn dInv (Set.Icc 0 D) := by
  intro x hx y hy hxy
  obtain ⟨-, hdx⟩ := hinv x hx
  obtain ⟨⟨-, hyp⟩, hdy⟩ := hinv y hy
  rcases hx.1.eq_or_lt with hx0 | hxpos
  · -- `x = 0`: the value at `0` is the largest possible value `p`.
    rw [← hx0, h0]
    exact hyp
  · -- `0 < x ≤ y`: both values lie in the positivity set of `d`.
    by_contra hcon
    have hlt : dInv x < dInv y := not_le.mp hcon
    have hxS : dInv x ∈ {t | 0 < d t} := by
      show 0 < d (dInv x)
      rw [hdx]
      exact hxpos
    have hyS : dInv y ∈ {t | 0 < d t} := by
      show 0 < d (dInv y)
      rw [hdy]
      exact hxpos.trans_le hxy
    have hd : d (dInv y) < d (dInv x) := hanti hxS hyS hlt
    rw [hdx, hdy] at hd
    exact not_le.mpr hd hxy

/-- A right inverse on `[0, T]` of a strictly monotone function is monotone on `[0, T]`. -/
private theorem A7_inverse_monotoneOn {s sInv : ℝ → ℝ} {T : ℝ}
    (hs : StrictMono s)
    (hinv : ∀ x ∈ Set.Icc 0 T, 0 ≤ sInv x ∧ s (sInv x) = x) :
    MonotoneOn sInv (Set.Icc 0 T) := by
  intro x hx y hy hxy
  rw [← hs.le_iff_le, (hinv x hx).2, (hinv y hy).2]
  exact hxy

theorem solution {N M : ℕ} (net : Network N M)
    (ΓA ΓB ΔA ΔB : Matrix N M)
    (h : Standing net)
    (hΓA : InBounds net ΓA) (hΓB : InBounds net ΓB)
    (hΔA : InBounds net ΔA) (hΔB : InBounds net ΔB)
    (hΓ : ΓA ≤ ΓB) (hΔ : ΔA ≤ ΔB) :
    ∀ i : Fin N, eStar net ΓB ΔB i ≤ eStar net ΓA ΔA i := by
  obtain ⟨-, -, -, -, hpar, -, hD, hS⟩ := h
  intro i
  have hθ : ∀ m k, 0 ≤ net.θ m k := fun m k => (hpar m k).1
  -- Rerouting: for each good, `(p - price + ι) * rbar` does not decrease from `A` to `B`.
  have hprice : ∀ m : Fin M,
      (net.p m - priceStar net ΓA m + net.ι m i) * rbar ΓA m i ≤
        (net.p m - priceStar net ΓB m + net.ι m i) * rbar ΓB m i := by
    intro m
    obtain ⟨-, -, -, hanti, -, htot, hinv, h0, -⟩ := hD m
    have hA : marketTotal (rbar ΓA m) ∈ Set.Icc 0 (net.d m 0) :=
      Set.Icc_subset_Icc_right htot (A7_marketTotal_rbar_mem hΓA m)
    have hB : marketTotal (rbar ΓB m) ∈ Set.Icc 0 (net.d m 0) :=
      Set.Icc_subset_Icc_right htot (A7_marketTotal_rbar_mem hΓB m)
    have hPBA : priceStar net ΓB m ≤ priceStar net ΓA m :=
      A7_inverse_antitoneOn hanti hinv h0 hA hB (A7_marketTotal_rbar_mono hΓA hΓB hΓ m)
    have hPAp : priceStar net ΓA m ≤ net.p m := (hinv _ hA).1.2
    have hι : 0 ≤ net.ι m i := (hpar m i).2.2.1
    have hfac : net.p m - priceStar net ΓA m + net.ι m i ≤
        net.p m - priceStar net ΓB m + net.ι m i := by linarith
    have hfac0 : 0 ≤ net.p m - priceStar net ΓB m + net.ι m i := by linarith
    exact mul_le_mul hfac (A7_rbar_mono hΓ m i) (A7_rbar_nonneg hΓA m i) hfac0
  -- Switching: for each good, `cost * sbar` does not decrease from `A` to `B`.
  have hcost : ∀ m : Fin M,
      costStar net ΔA m * sbar net ΔA m i ≤ costStar net ΔB m * sbar net ΔB m i := by
    intro m
    obtain ⟨-, -, hmono, -, -, hinv, -⟩ := hS m
    have hA : marketTotal (sbar net ΔA m) ∈ Set.Icc 0 (totalOrders net m) :=
      A7_marketTotal_sbar_mem hθ hΔA m
    have hB : marketTotal (sbar net ΔB m) ∈ Set.Icc 0 (totalOrders net m) :=
      A7_marketTotal_sbar_mem hθ hΔB m
    have hCAB : costStar net ΔA m ≤ costStar net ΔB m :=
      A7_inverse_monotoneOn hmono hinv hA hB (A7_marketTotal_sbar_mono net hΔ m)
    have hCA0 : 0 ≤ costStar net ΔA m := (hinv _ hA).1
    exact mul_le_mul hCAB (A7_sbar_mono net hΔ m i) (A7_sbar_nonneg net ΔA m i)
      (hCA0.trans hCAB)
  -- Sum over the goods.
  have h1 :
      (∑ m : Fin M, net.p m * ((∑ j : Fin N, net.o m i j) - rbar ΓB m i)) +
        (∑ m : Fin M, (priceStar net ΓB m * rbar ΓB m i - net.ι m i * rbar ΓB m i)) ≤
      (∑ m : Fin M, net.p m * ((∑ j : Fin N, net.o m i j) - rbar ΓA m i)) +
        (∑ m : Fin M, (priceStar net ΓA m * rbar ΓA m i - net.ι m i * rbar ΓA m i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    linarith [hprice m]
  have h2 :
      (∑ m : Fin M, (net.b m i * sbar net ΔB m i - costStar net ΔB m * sbar net ΔB m i)) -
        (∑ m : Fin M, net.b m i * sbar net ΔB m i) ≤
      (∑ m : Fin M, (net.b m i * sbar net ΔA m i - costStar net ΔA m * sbar net ΔA m i)) -
        (∑ m : Fin M, net.b m i * sbar net ΔA m i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro m _
    linarith [hcost m]
  unfold eStar
  linarith [h1, h2]
