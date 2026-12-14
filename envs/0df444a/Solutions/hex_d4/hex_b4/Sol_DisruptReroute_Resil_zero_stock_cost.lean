-- Prove2me | solution 1 for DisruptReroute.Resil.zero_stock_cost
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:50.101227+00:00
-- url     : https://prove2.me/submissions/cf551e7c-2fea-4eaf-a6c8-d33428bc6f7b

import Mathlib
import Definitions.hex_fa.hex_c2.Def_DisruptReroute_Resil_Risk
import Definitions.hex_de.hex_94.Def_DisruptReroute_Resil_Diversification

/-!
# Equality of aggregate costs at zero safety stock

At zero safety stock the aggregate switching and inventory cost of a tiered network
depends on the order quantities only through the row sums `∑ j, O.order m k j`
(the total amount of good `m` sold by firm `k`).  A more diversified network has the
same row sums, hence the same fundamental-default set and the same aggregate cost.
-/

open DisruptReroute.Resil

/-- The total sales of a firm at its own tier are the sum of the orders of its buyers. -/
private theorem rowSum_eq_buyers {N M : ℕ} (O : OrderNetwork N M) (tier : Fin N → ℕ)
    (k : Fin N) :
    (∑ j, O.order (tier k) k j) = ∑ j ∈ buyers O tier k, O.order (tier k) k j := by
  unfold buyers
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 0 < O.order (tier k) k j
  · rw [if_pos h]
  · rw [if_neg h]
    exact le_antisymm (not_lt.mp h) (O.order_nonneg _ _ _)

/-- In a tiered network a firm sells nothing but the good of its own tier. -/
private theorem order_eq_zero_of_tier_ne {N M : ℕ} (O : OrderNetwork N M)
    (tier : Fin N → ℕ) (hO : IsTiered O tier) (m : ℕ) (k : Fin N) (hm : tier k ≠ m)
    (j : Fin N) : O.order m k j = 0 := by
  by_contra h
  have hpos : 0 < O.order m k j := lt_of_le_of_ne (O.order_nonneg m k j) (Ne.symm h)
  exact hm (hO.2.1 m k j hpos).1

/-- The two networks have the same row sums of orders, for every good and every seller. -/
private theorem rowSum_eq {N M : ℕ} (A B : OrderNetwork N M) (tier : Fin N → ℕ)
    (hA : IsTiered A tier) (hB : IsTiered B tier)
    (hDiv : MoreDiversified A B tier) (m : ℕ) (k : Fin N) :
    (∑ j, A.order m k j) = ∑ j, B.order m k j := by
  by_cases hm : tier k = m
  · subst hm
    rw [rowSum_eq_buyers A tier k, rowSum_eq_buyers B tier k]
    exact (hDiv k).2.1
  · rw [Finset.sum_congr rfl (fun j _ => order_eq_zero_of_tier_ne A tier hA m k hm j),
      Finset.sum_congr rfl (fun j _ => order_eq_zero_of_tier_ne B tier hB m k hm j)]

/-- At zero safety stock the fundamental-default sets of the two networks coincide. -/
private theorem D0_eq {N M : ℕ} (R : RiskData N M) (A B : OrderNetwork N M)
    (tier : Fin N → ℕ) (hA : IsTiered A tier) (hB : IsTiered B tier)
    (hDiv : MoreDiversified A B tier) (c : Fin N → ℝ) :
    D0 R A c 0 = D0 R B c 0 := by
  unfold D0
  apply Finset.filter_congr
  intro i _
  have h : (∑ m ∈ Finset.Icc 1 M,
        (R.price m * (∑ j, A.order m i j) - 0 * R.holding m i)) =
      ∑ m ∈ Finset.Icc 1 M,
        (R.price m * (∑ j, B.order m i j) - 0 * R.holding m i) :=
    Finset.sum_congr rfl (fun m _ => by rw [rowSum_eq A B tier hA hB hDiv m i])
  rw [h]

/-- At zero safety stock the switched demand is the plain sum of the defaulted orders. -/
private theorem sigmaSw_zero {N M : ℕ} (O : OrderNetwork N M) (X : Finset (Fin N))
    (m : ℕ) (i : Fin N) :
    sigmaSw O X 0 m i = ∑ k ∈ X, O.order m k i := by
  unfold sigmaSw
  rw [sub_zero]
  exact max_eq_right (Finset.sum_nonneg (fun k _ => O.order_nonneg m k i))

/-- Total switched demand for good `m` at zero safety stock, grouped by defaulted seller. -/
private theorem sum_sigmaSw_zero {N M : ℕ} (O : OrderNetwork N M) (X : Finset (Fin N))
    (m : ℕ) :
    (∑ i, sigmaSw O X 0 m i) = ∑ k ∈ X, ∑ i, O.order m k i := by
  rw [Finset.sum_congr rfl (fun i _ => sigmaSw_zero O X m i)]
  exact Finset.sum_comm

/-- The aggregate cost at zero safety stock, grouped by good: it only involves the row
sums of the orders of the fundamentally defaulted firms. -/
private theorem sum_zetaI_zero {N M : ℕ} (R : RiskData N M) (O : OrderNetwork N M)
    (c : Fin N → ℝ) :
    (∑ i, zetaI R O c 0 i) =
      ∑ m ∈ Finset.Icc 1 M,
        (∑ k ∈ D0 R O c 0, ∑ i, O.order m k i) *
          R.sInv m (∑ k ∈ D0 R O c 0, ∑ i, O.order m k i) := by
  unfold zetaI
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← sum_sigmaSw_zero O (D0 R O c 0) m, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_mul, zero_add]

/-- Proof of Theorem 5.1, EC p. 18, equality at zero safety stock. -/
theorem solution {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (R : RiskData N M) (A B : OrderNetwork N M) (tier : Fin N → ℕ)
    (hA : IsTiered A tier) (hB : IsTiered B tier)
    (hDiv : MoreDiversified A B tier) (c : Fin N → ℝ) :
    (∑ i, zetaI R A c 0 i) = (∑ i, zetaI R B c 0 i) := by
  rw [sum_zetaI_zero R A c, sum_zetaI_zero R B c, D0_eq R A B tier hA hB hDiv c]
  apply Finset.sum_congr rfl
  intro m _
  have h : (∑ k ∈ D0 R B c 0, ∑ i, A.order m k i) =
      ∑ k ∈ D0 R B c 0, ∑ i, B.order m k i :=
    Finset.sum_congr rfl (fun k _ => rowSum_eq A B tier hA hB hDiv m k)
  rw [h]
