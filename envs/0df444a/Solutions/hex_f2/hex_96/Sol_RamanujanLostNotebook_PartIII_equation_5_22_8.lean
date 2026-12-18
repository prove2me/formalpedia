-- Prove2me | solution 1 for RamanujanLostNotebook.PartIII.equation_5_22_8
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:14:09.179481+00:00
-- url     : https://prove2.me/submissions/5e0b42b4-7c40-4003-9a86-c0d89aa4b142

import Mathlib
import Definitions.hex_f2.hex_79.Def_RamanujanLostNotebook_PartIII_ch05_ch05EtaCoeff
import Definitions.hex_79.hex_08.Def_RamanujanLostNotebook_PartIII_ch05_ch05EulerPower
import Definitions.hex_77.hex_94.Def_RamanujanLostNotebook_PartIII_ch05_ch05Partition
import Definitions.hex_26.hex_da.Def_RamanujanLostNotebook_PartIII_ch05_ch05PartitionZ

open RamanujanLostNotebook.PartIII

noncomputable section
open PowerSeries PowerSeries.WithPiTopology Filter Topology

private abbrev S := PowerSeries ℤ
local notation "V" => (PowerSeries.expand 5 (by decide) (R := ℤ))
private def E : S := pentagonalSeries ℤ
private def P : S := invOfUnit E 1

private lemma EP : E * P = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff_apply, show 0 = pentagonal 0 by decide]
  simp [E]

private lemma PE : P * E = 1 := (mul_comm _ _).trans EP

-- Compare the exact polynomial in the question with 1/E modulo X^(n+1).
private lemma partition_coeff (n : ℕ) : ch05Partition n = coeff n P := by
  let I := Ideal.span ({(X : S) ^ (n+1)} : Set S)
  let π := Ideal.Quotient.mk I
  have kill (k : ℕ) (hk : n < k) : π (X ^ k) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ hk
  have ev : ∀ᶠ s in atTop, ∀ i ∈ Finset.range (n+1),
      coeff i (∏ k ∈ s, (1 - X ^ (k+1) : S)) = coeff i E :=
    (eventually_all_finset _).mpr fun i _ => coeff_prod_one_sub_X_pow_eventually_eq ℤ i
  have hE : π E = ∏ k ∈ Finset.range n, π (1 - X ^ (k+1)) := by
    obtain ⟨s, hs, h⟩ := ((eventually_ge_atTop (Finset.range n)).and ev).exists
    have eq : π (∏ k ∈ s, (1 - X ^ (k+1) : S)) = π E := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
      intro i hi
      rw [map_sub, h i (Finset.mem_range.mpr hi), sub_self]
    rw [← eq, map_prod]
    exact (Finset.prod_subset hs fun k _ hk => by
      rw [map_sub, map_one, kill _ (by simp at hk; omega), sub_zero]).symm
  let ι : Polynomial ℤ →+* S := Polynomial.coeToPowerSeries.ringHom
  have eq : π (ι (ch05EulerPower 1 (-1) n)) * π E = 1 := by
    have hi : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext; simp
    simp only [ch05EulerPower, hi, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      show ¬ (0 : ℤ) ≤ -1 by decide, if_false, one_mul, Int.natAbs_neg, Int.natAbs_one,
      Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, map_one, map_prod, hE]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k _
    rw [← map_mul]
    simp only [map_sum, map_pow, show ι Polynomial.X = X from Polynomial.coe_X,
      Nat.add_comm 1 k, pow_mul]
    rw [geom_sum_mul_neg, map_sub, map_one, ← pow_mul, kill _ (by nlinarith), sub_zero]
  have hp : π (ι (ch05EulerPower 1 (-1) n)) = π P := by
    calc
      _ = π (ι (ch05EulerPower 1 (-1) n)) * π (E * P) := by rw [EP, map_one, mul_one]
      _ = _ := by rw [map_mul, ← mul_assoc, eq, one_mul]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at hp
  have hc := hp n (by omega)
  rw [map_sub, sub_eq_zero] at hc
  simpa only [ch05Partition, ch05EtaCoeff, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ι, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe] using hc

-- U retains the terms of degree divisible by five and divides their degrees by five.
private def U : S →+ S where
  toFun f := PowerSeries.mk fun n => coeff (5*n) f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

private lemma coeff_U (f : S) (n : ℕ) : coeff n (U f) = coeff (5*n) f := by simp [U]

private lemma U_mul (f g : S) : U (V f * g) = f * U g := by
  ext n
  rw [coeff_U, coeff_mul, coeff_mul]
  let d : ℕ × ℕ → ℕ × ℕ := Prod.map (5 * ·) (5 * ·)
  have inj : Function.Injective d := by
    rintro ⟨i,j⟩ ⟨k,l⟩; simp [d]
  rw [← Finset.sum_preimage d _ inj.injOn]
  · have eq : (Finset.HasAntidiagonal.antidiagonal (5*n)).preimage d inj.injOn =
        Finset.HasAntidiagonal.antidiagonal n := by
      ext ⟨i,j⟩; simp [d]; omega
    rw [eq]
    simp [d, coeff_U]
  · rintro ⟨i,j⟩ hij h
    simp at hij
    have hi : ¬ 5 ∣ i := by
      intro h'
      exact h ⟨(i/5,j/5), by simp [d]; omega⟩
    rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

private lemma U_V (f : S) : U (V f) = f := by ext; simp [coeff_U]

private lemma U_const (m : ℕ) (f : S) : U (m * f) = m * U f := by
  simpa using U_mul m f

-- The three residue classes of the generalized pentagonal numbers.
private def part (r : ℕ) : S := PowerSeries.mk fun n =>
  if n % 5 = r then coeff n E else 0

private lemma pent_res (k : ℤ) :
    pentagonal k % 5 = if k % 5 = 1 then 1 else
      if k % 5 = 0 ∨ k % 5 = 2 then 0 else 2 := by
  have h := congrArg (· % 5) (two_mul_natCast_pentagonal k)
  rw [Int.mul_emod k, Int.sub_emod, Int.mul_emod 3] at h
  have h' : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases h' with a|a|a|a|a <;> norm_num [a] at h ⊢ <;> omega

private lemma pent_shift (k : ℤ) : pentagonal (1-5*k) = 25*pentagonal k + 1 := by
  apply Int.ofNat_inj.mp
  push_cast
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination two_mul_natCast_pentagonal (1-5*k) - 25 * two_mul_natCast_pentagonal k

private def B : S := X * V (V E)

private lemma part_one : part 1 = -B := by
  have shift (m : ℕ) : coeff (25*m+1) B = coeff m E := by
    rw [B, coeff_succ_X_mul, show 25*m = 5*(5*m) by ring, coeff_expand_mul, coeff_expand_mul]
  have cp (k : ℤ) : coeff (pentagonal (1-5*k)) E = - coeff (pentagonal k) E := by
    have hs : (1-5*k).negOnePow = -(k.negOnePow) := by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]; omega
    simp [E, hs]
  ext n
  rw [part, coeff_mk, map_neg]
  by_cases hn : n % 25 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 25*m+1 := ⟨n/25, by omega⟩
    rw [if_pos (by omega), shift]
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hm
      rw [← pent_shift, cp]
    · have h : 25*m+1 ∉ Set.range pentagonal := by
        rintro ⟨k,hk⟩
        have hh := pent_res k
        have : k % 5 = 1 := by split_ifs at hh <;> omega
        obtain ⟨l,rfl⟩ : ∃ l, k = 1-5*l := ⟨-(k/5), by omega⟩
        rw [pent_shift] at hk
        exact hm ⟨l, by omega⟩
      rw [E, coeff_pentagonalSeries_eq_zero _ h, coeff_pentagonalSeries_eq_zero _ hm, neg_zero]
  · have hb : coeff n B = 0 := by
      cases n with
      | zero => simp [B]
      | succ n =>
        rw [B, coeff_succ_X_mul, ← expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]
    rw [hb, neg_zero]
    split_ifs with h
    · apply coeff_pentagonalSeries_eq_zero
      rintro ⟨k,rfl⟩
      have hh := pent_res k
      have : k % 5 = 1 := by split_ifs at hh <;> omega
      obtain ⟨l,rfl⟩ : ∃ l, k = 1-5*l := ⟨-(k/5), by omega⟩
      rw [pent_shift] at hn
      omega
    · rfl

private lemma dissection : E = part 0 - B + part 2 := by
  rw [sub_eq_add_neg, ← part_one]
  ext n
  simp only [map_add, part, coeff_mk]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    have hc : pentagonal k % 5 = 0 ∨ pentagonal k % 5 = 1 ∨ pentagonal k % 5 = 2 := by
      rw [pent_res]; split_ifs <;> decide
    rcases hc with h|h|h <;> simp [h]
  · simp [E, coeff_pentagonalSeries_eq_zero ℤ h]

-- The reflection below cancels the signed lattice sum on j-1 = 2(i-1) mod 5.
private def pairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.HasAntidiagonal.antidiagonal n).preimage (Prod.map pentagonal pentagonal)
    (pentagonal_injective.prodMap pentagonal_injective).injOn

private lemma pairs_mem (n : ℕ) (p : ℤ × ℤ) :
    p ∈ pairs n ↔ pentagonal p.1 + pentagonal p.2 = n := by simp [pairs]

private def signPair (p : ℤ × ℤ) : ℤ := (p.1+p.2).negOnePow

private lemma pair_sum (n r s : ℕ) : coeff n (part r * part s) =
    ∑ p ∈ pairs n, if pentagonal p.1 % 5 = r ∧ pentagonal p.2 % 5 = s
      then signPair p else 0 := by
  rw [coeff_mul, ← Finset.sum_preimage (Prod.map pentagonal pentagonal) _
    (pentagonal_injective.prodMap pentagonal_injective).injOn]
  · apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [Prod.map_fst, Prod.map_snd, part, E, coeff_mk, coeff_pentagonalSeries_pentagonal,
      Int.cast_id, signPair, Int.negOnePow_add, Units.val_mul]
    split_ifs <;> simp_all
  · rintro ⟨i,j⟩ _ h
    by_cases hi : i ∈ Set.range pentagonal
    · have hj : j ∉ Set.range pentagonal := by
        rintro ⟨l,rfl⟩
        obtain ⟨k,rfl⟩ := hi
        exact h ⟨(k,l), rfl⟩
      simp [part, E, coeff_pentagonalSeries_eq_zero ℤ hj]
    · simp [part, E, coeff_pentagonalSeries_eq_zero ℤ hi]

private def flipPair (p : ℤ × ℤ) : ℤ × ℤ :=
  ((3*p.1-4*p.2+1)/5, (-4*p.1-3*p.2+2)/5)

private lemma flip_preserves (i j : ℤ) (h : (j-2*i+1)%5 = 0) :
    pentagonal (flipPair (i,j)).1 + pentagonal (flipPair (i,j)).2 =
      pentagonal i + pentagonal j := by
  let x := (flipPair (i,j)).1
  let y := (flipPair (i,j)).2
  have hx : 5*x = 3*i-4*j+1 := by dsimp [x,flipPair]; omega
  have hy : 5*y = -4*i-3*j+2 := by dsimp [y,flipPair]; omega
  have eq : 50 * ((pentagonal x : ℤ) + pentagonal y - pentagonal i - pentagonal j) = 0 := by
    linear_combination 25 * two_mul_natCast_pentagonal x + 25 * two_mul_natCast_pentagonal y -
      25 * two_mul_natCast_pentagonal i - 25 * two_mul_natCast_pentagonal j +
      (15*x + 3*(3*i-4*j+1) - 5) * hx + (15*y + 3*(-4*i-3*j+2) - 5) * hy
  change pentagonal x + pentagonal y = _
  omega

private lemma line_sum (n : ℕ) : (∑ p ∈ pairs n,
    if (p.2-2*p.1+1)%5 = 0 then signPair p else 0) = 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_involution (fun p _ => flipPair p)
  · rintro ⟨i,j⟩ h
    have hs : ((flipPair (i,j)).1 + (flipPair (i,j)).2).negOnePow =
        - (i+j).negOnePow := by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
      simp only [Finset.mem_filter] at h
      dsimp [flipPair]; omega
    simp [signPair, hs]
  · rintro ⟨i,j⟩ h _
    simp only [Finset.mem_filter] at h
    simp [flipPair]; omega
  · rintro ⟨i,j⟩ h
    rw [Finset.mem_filter, pairs_mem] at h ⊢
    rw [flip_preserves i j h.2]
    exact ⟨h.1, by dsimp [flipPair]; omega⟩
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter] at h
    simp [flipPair]; omega

private lemma parts_product : part 0 * part 2 = -B^2 := by
  have eq : part 0 * part 2 + part 2 * part 0 + part 1 * part 1 + part 1 * part 1 = 0 := by
    ext n
    have sw : (∑ p ∈ pairs n, if (p.1-2*p.2+1)%5 = 0 then signPair p else 0) = 0 := by
      refine Eq.trans ?_ (line_sum n)
      apply Finset.sum_equiv (Equiv.prodComm _ _)
      · simp [pairs_mem, add_comm]
      · simp [signPair, add_comm]
    simp only [map_add, pair_sum, map_zero]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (line_sum n) sw).trans (zero_add _))
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    have cases5 (i : ℤ) : i%5=0 ∨ i%5=1 ∨ i%5=2 ∨ i%5=3 ∨ i%5=4 := by omega
    dsimp only
    rw [pent_res, pent_res, Int.add_emod (j-2*i), Int.sub_emod j, Int.mul_emod 2 i,
      Int.add_emod (i-2*j), Int.sub_emod i, Int.mul_emod 2 j]
    rcases cases5 i with a|a|a|a|a <;> rcases cases5 j with b|b|b|b|b <;>
      norm_num [a, b]
  rw [mul_comm (part 2), part_one] at eq
  apply mul_left_cancel₀ (show (2 : S) ≠ 0 by
    intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; omega)
  linear_combination eq

-- Norm under X ↦ z^i X. Pair the i-th factor with the (-i)-th factor.
private lemma root_pairs {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 5) :
    (z+z^4)+(z^2+z^3) = -1 ∧ (z+z^4)*(z^2+z^3) = -1 := by
  have h := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  constructor
  · linear_combination h
  · linear_combination h + (z+z^2)*hz.pow_eq_one

private lemma norm_five {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 5) (a b c : R) (hac : a*c = -b^2) :
    (∏ i ∈ Finset.range 5, (a - z^i*b + (z^i)^2*c)) =
      let e := a-b+c
      e^5 + 5*b*e^4 + 15*b^2*e^3 + 25*b^3*e^2 + 25*b^4*e := by
  let t := z+z^4
  let u := z^2+z^3
  have h5 := hz.pow_eq_one
  have h6 : z^6 = z := by rw [show 6 = 5+1 by rfl, pow_succ, h5, one_mul]
  have h8 : z^8 = z^3 := by rw [show 8 = 5+3 by rfl, pow_add, h5, one_mul]
  obtain ⟨hs,hp⟩ : t+u = -1 ∧ t*u = -1 := root_pairs hz
  let A := (a+c)^2 - 2*(a*c) + b^2
  let D := b*(a+c)
  have pair (x y : R) (h : x*y=1) :
      (a-x*b+x^2*c)*(a-y*b+y^2*c) = A - (x+y)*D + (x^2+y^2)*(a*c) := by
    dsimp [A,D]
    linear_combination (b^2 - (x+y)*b*c + (x*y+1)*c^2) * h
  have p1 := pair z (z^4) (by rw [← pow_succ', h5])
  have p2 := pair (z^2) (z^3) (by rw [← pow_add]; exact h5)
  conv_rhs at p1 => rw [← pow_mul, show 4*2 = 8 by rfl, h8]
  conv_rhs at p2 => rw [← pow_mul, ← pow_mul, show 3*2 = 6 by rfl, h6, add_comm (z^(2*2)) z]
  have aux : (A-t*D+u*(a*c))*(A-u*D+t*(a*c)) =
      A^2+A*(D-a*c)-D^2-(a*c)^2-3*D*(a*c) := by
    linear_combination (-A*D + A*(a*c) - (t+u-1)*D*(a*c)) * hs + (D+a*c)^2 * hp
  let f (i : ℕ) := a-z^i*b+(z^i)^2*c
  calc
    _ = (a-b+c)*((f 1*f 4)*(f 2*f 3)) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, f]; ring
    _ = (a-b+c)*(A^2+A*(D-a*c)-D^2-(a*c)^2-3*D*(a*c)) := by
      rw [← aux, show f 1*f 4 = A-t*D+u*(a*c) by simpa only [f, pow_one] using p1,
        show f 2*f 3 = A-u*D+t*(a*c) from p2]
    _ = _ := by dsimp [A,D]; rw [hac]; ring

private lemma norm_linear {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 5) (x : R) :
    (∏ i ∈ Finset.range 5, (1 - z^i*x)) = 1-x^5 := by
  let t := z+z^4
  let u := z^2+z^3
  obtain ⟨hs,hp⟩ : t+u = -1 ∧ t*u = -1 := root_pairs hz
  have h5 := hz.pow_eq_one
  have pair (a b : R) (hab : a*b=1) :
      (1-a*x)*(1-b*x) = 1-(a+b)*x+x^2 := by linear_combination x^2 * hab
  calc
    _ = (1-x)*((1-z*x)*(1-z^4*x)*((1-z^2*x)*(1-z^3*x))) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]; ring
    _ = (1-x)*((1-t*x+x^2)*(1-u*x+x^2)) := by
      rw [pair z _ (by rw [← pow_succ', h5]), pair (z^2) _ (by rw [← pow_add]; exact h5)]
    _ = _ := by linear_combination -(1-x)*x*(1+x^2)*hs + (1-x)*x^2*hp

private abbrev T := PowerSeries ℂ
private def L : S →+* T := PowerSeries.map (Int.castRingHom ℂ)

private lemma cont_L : Continuous L := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simp only [L, coeff_map]
  exact ((continuous_of_discreteTopology (f := Int.castRingHom ℂ)).comp
    (continuous_coeff ℤ n)).tendsto f

private lemma cont_V : Continuous V := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_expand]
  by_cases h : 5 ∣ n
  · simp only [if_pos h]; exact (continuous_coeff ℤ _).tendsto f
  · simp only [if_neg h]; exact tendsto_const_nhds

private lemma cont_scale (z : ℂ) : Continuous (rescale z) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_rescale]
  exact tendsto_const_nhds.mul ((continuous_coeff ℂ _).tendsto f)

private def factors (d k : ℕ) : T := 1-X^(d*(k+1))

private lemma prod_factors :
    HasProd (factors 1) (L E) ∧ HasProd (factors 5) (L (V E)) ∧
    HasProd (factors 25) (L (V (V E))) := by
  have h := hasProd_one_sub_X_pow ℤ
  refine ⟨(h.map L cont_L).congr_fun ?_, ((h.map V cont_V).map L cont_L).congr_fun ?_,
    (((h.map V cont_V).map V cont_V).map L cont_L).congr_fun ?_⟩ <;>
    intro k <;> simp [factors, L, ← pow_mul]
  ring

private def fifth (d k : ℕ) : T := if 5 ∣ k+1 then factors d k else 1

private lemma prod_fifth (d : ℕ) (f : T) (h : HasProd (factors (d*5)) f) :
    HasProd (fifth d) f := by
  let g (k : ℕ) := 5*k+4
  have hg : Function.Injective g := by intro i j; dsimp [g]; omega
  rw [← hg.hasProd_iff]
  · apply h.congr_fun
    intro k
    simp only [Function.comp_apply, fifth, g, if_pos (show 5 ∣ 5*k+4+1 by omega),
      factors, show d*(5*k+4+1) = d*5*(k+1) by ring]
  · intro k hk
    exact if_neg (fun h => hk ⟨k/5, by dsimp [g]; omega⟩)

private lemma norm_factor {z : ℂ} (hz : IsPrimitiveRoot z 5) (k : ℕ) :
    (∏ i ∈ Finset.range 5, rescale (z^i) (factors 1 k)) * fifth 5 k =
      factors 5 k * (fifth 1 k)^5 := by
  have e (i : ℕ) : rescale (z^i) (factors 1 k) =
      1 - C (z^(k+1))^i*X^(k+1) := by
    simp only [factors, one_mul, map_sub, map_one, map_pow, rescale_X, mul_pow,
      ← pow_mul, Nat.mul_comm i (k+1)]
  simp only [e, fifth]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd _).mpr h]
    simp [factors, mul_comm]
  · have h' := hz.pow_of_coprime (k+1)
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h))
    rw [norm_linear (h'.map_of_injective (f := C) C_injective), mul_one, one_pow, mul_one]
    simp only [factors, ← pow_mul, Nat.mul_comm 5]

private lemma norm_product {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    (∏ i ∈ Finset.range 5, rescale (z^i) (L E)) * L (V (V E)) = L (V E)^6 := by
  obtain ⟨h,h5,h25⟩ := prod_factors
  have hh : HasProd (fun k => ∏ i ∈ Finset.range 5, rescale (z^i) (factors 1 k))
      (∏ i ∈ Finset.range 5, rescale (z^i) (L E)) :=
    hasProd_prod fun i _ => h.map _ (cont_scale (z^i))
  rw [show L (V E)^6 = L (V E) * L (V E)^5 by ring]
  apply (hh.mul (prod_fifth 5 _ h25)).unique
  exact (h5.mul ((prod_fifth 1 _ h5).pow 5)).congr_fun (norm_factor hz)

private lemma scale_part {w : ℂ} (hw : w^5 = 1) (r : ℕ) :
    rescale w (L (part r)) = C w ^ r * L (part r) := by
  ext n
  rw [coeff_rescale, ← map_pow, coeff_C_mul, L, coeff_map, part, coeff_mk]
  split_ifs with h
  · have eq : w^n = w^r := by
      conv_lhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, hw, one_pow, mul_one, h]
    rw [eq]
  · simp

private lemma modular_eq :
    (E^5 + 5*B*E^4 + 15*B^2*E^3 + 25*B^3*E^2 + 25*B^4*E) * V (V E) = (V E)^6 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 5 := ⟨_, Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  have sc (i : ℕ) : rescale (z^i) (L E) =
      L (part 0) - C z ^ i * L B + (C z ^ i)^2 * L (part 2) := by
    have hi : (z^i)^5 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have h1 := scale_part hi 1
    rw [part_one, map_neg, map_neg, pow_one, mul_neg, neg_inj] at h1
    rw [dissection, map_add, map_sub, map_add, map_sub, scale_part hi, scale_part hi,
      h1, map_pow, pow_zero, one_mul]
  have ac : L (part 0)*L (part 2) = -L B^2 := by
    rw [← map_mul, parts_product, map_neg, map_pow]
  have h := norm_product hz
  simp only [sc] at h
  rw [norm_five (hz.map_of_injective (f := C) C_injective) _ _ _ ac] at h
  apply (show Function.Injective L from PowerSeries.map_injective _ Int.cast_injective)
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rwa [show L E = L (part 0)-L B+L (part 2) by rw [dissection, map_add, map_sub]]

-- Z^6 = W(X^5) W(X). J incorporates the common unit in the norm identity.
private def Z : S := B * P
private def W : S := X * (V E)^6 * P^6
private def N : S := E^5 + 5*B*E^4 + 15*B^2*E^3 + 25*B^3*E^2 + 25*B^4*E
private def J : S →+ S := (AddMonoidHom.mulLeft (V E * P^6)).comp U

private lemma J_apply (f : S) : J f = V E * P^6 * U f := rfl

private lemma ZE : Z*E = B := by rw [Z, mul_assoc, PE, mul_one]

private lemma Z_six : Z^6 = V W * W := by
  have h : (V P)^6 * (V E)^6 = 1 := by rw [← mul_pow, ← map_mul, PE, map_one, one_pow]
  simp only [Z, B, W, map_mul, map_pow, expand_X]
  linear_combination -X^6*(V (V E))^6*P^6*h

private lemma J_norm (f : S) : J (N*f) = U f := by
  have h : V (V E * P^6) * N = 1 := by
    rw [map_mul, map_pow, mul_right_comm, mul_comm (V (V E)), N, modular_eq,
      ← mul_pow, ← map_mul, EP, map_one, one_pow]
  rw [J_apply, ← U_mul, ← mul_assoc, h, one_mul]

private lemma J_B (f : S) : J (B^5*f) = W * U f := by
  have h : B^5 = V (X*(V E)^5) := by rw [B, mul_pow, map_mul, expand_X, map_pow]
  rw [h, J_apply, U_mul, W]; ring

private lemma J_B_five : J (B^5) = W := by
  have h : U 1 = 1 := by simpa using U_V 1
  simpa [h] using J_B 1

private lemma lin_num (F : S →+ S) (n : ℕ) [n.AtLeastTwo] (f : S) :
    F (ofNat(n) * f) = ofNat(n) * F f := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul F (OfNat.ofNat n : ℕ) f

private lemma J_off (k r s : ℕ) (hk : ¬ 5 ∣ k+s*r) :
    J (B^k*(part s)^r) = 0 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 5 := ⟨_, Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  have hb : rescale z (L B) = C z * L B := by
    have h := scale_part hz.pow_eq_one 1
    rwa [part_one, map_neg, map_neg, pow_one, mul_neg, neg_inj] at h
  let f := B^k*(part s)^r
  have hs : rescale z (L f) = C (z^(k+s*r)) * L f := by
    simp only [f, map_mul, map_pow, hb, scale_part hz.pow_eq_one, mul_pow, pow_add, pow_mul]
    ring
  have hu : U f = 0 := by
    ext n
    rw [coeff_U, map_zero]
    have h := congrArg (coeff (5*n)) hs
    rw [coeff_rescale, coeff_C_mul, pow_mul, hz.pow_eq_one, one_pow, one_mul] at h
    have hc : coeff (5*n) (L f) = 0 := by
      by_contra hne
      apply hk
      rw [← hz.pow_eq_one_iff_dvd]
      exact mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)
    simpa [L] using hc
  rw [J_apply, hu, mul_zero]

-- Initial values of the extraction recurrence. Only the central terms survive.
private lemma J_centers :
    J (B^4*E) = -W ∧ J (B^3*E^2) = -W ∧
    J (B^2*E^3) = 5*W ∧ J (B*E^4) = -(5*W) := by
  have off (k r : ℕ) (h : ¬5 ∣ k+0*r) (h' : ¬5 ∣ k+2*r) :
      J (B^k*((part 0)^r+(part 2)^r)) = 0 := by
    rw [mul_add, map_add, J_off _ _ _ h, J_off _ _ _ h', add_zero]
  have a := off 4 1 (by decide) (by decide)
  have b := off 3 2 (by decide) (by decide)
  have c := off 2 3 (by decide) (by decide)
  have d := off 1 4 (by decide) (by decide)
  rw [show B^4*(part 0^1+part 2^1) = B^4*E+B^5 by rw [dissection]; ring] at a
  rw [show B^3*(part 0^2+part 2^2) = B^3*E^2+2*(B^4*E)+3*B^5 by
    rw [dissection]; linear_combination -2*B^3*parts_product] at b
  rw [show B^2*(part 0^3+part 2^3) = B^2*E^3+3*(B^3*E^2)+6*(B^4*E)+4*B^5 by
    rw [dissection]; linear_combination -3*B^2*(part 0+part 2)*parts_product] at c
  rw [show B^1*(part 0^4+part 2^4) =
      B*E^4+4*(B^2*E^3)+10*(B^3*E^2)+12*(B^4*E)+7*B^5 by
    rw [dissection]
    linear_combination B*(-4*(part 0+part 2)^2+2*(part 0*part 2-B^2))*parts_product] at d
  simp only [map_add, lin_num, J_B_five] at a b c d
  have ha : J (B^4*E) = -W := by linear_combination a
  have hb : J (B^3*E^2) = -W := by linear_combination b - 2*ha
  have hc : J (B^2*E^3) = 5*W := by linear_combination c - 3*hb - 6*ha
  exact ⟨ha,hb,hc,by linear_combination d - 4*hc - 10*hb - 12*ha⟩

private lemma initial :
    U Z = 5*W ∧
    U (Z^2) = 10*W + 25*(W*U Z) ∧
    U (Z^3) = 9*W + 25*(W*U Z) + 25*(W*U (Z^2)) ∧
    U (Z^4) = 4*W + 15*(W*U Z) + 25*(W*U (Z^2)) + 25*(W*U (Z^3)) := by
  obtain ⟨a,b,c,d⟩ := J_centers
  have h1 : N*Z = B*E^4 + 5*(B^2*E^3) + 15*(B^3*E^2) + 25*(B^4*E) + 25*B^5 := by
    rw [N, ← ZE]; ring
  have h2 : N*Z^2 = B^2*E^3 + 5*(B^3*E^2) + 15*(B^4*E) + 25*B^5 + 25*(B^5*Z) := by
    rw [N, ← ZE]; ring
  have h3 : N*Z^3 = B^3*E^2 + 5*(B^4*E) + 15*B^5 + 25*(B^5*Z) + 25*(B^5*Z^2) := by
    rw [N, ← ZE]; ring
  have h4 : N*Z^4 = B^4*E + 5*B^5 + 15*(B^5*Z) + 25*(B^5*Z^2) + 25*(B^5*Z^3) := by
    rw [N, ← ZE]; ring
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rw [← J_norm]
    simp only [h1,h2,h3,h4,map_add,lin_num,J_B,J_B_five,a,b,c,d]
    ring

private lemma recurrence (k : ℕ) : U (Z^(k+5)) = W*U (Z^k) + 5*(W*U (Z^(k+1))) +
    15*(W*U (Z^(k+2))) + 25*(W*U (Z^(k+3))) + 25*(W*U (Z^(k+4))) := by
  have h : N*Z^(k+5) = B^5*Z^k + 5*(B^5*Z^(k+1)) + 15*(B^5*Z^(k+2)) +
      25*(B^5*Z^(k+3)) + 25*(B^5*Z^(k+4)) := by rw [N, ← ZE]; ring
  rw [← J_norm, h]
  simp only [map_add, lin_num, J_B]

-- Finite sums of monomials 5^v W^j. The bounds need not be sharp.
private inductive SumW (p : ℕ → ℕ → Prop) : S → Prop
  | zero : SumW p 0
  | mon (v j : ℕ) (h : p v j) : SumW p (5^v * W^j)
  | add {f g : S} (hf : SumW p f) (hg : SumW p g) : SumW p (f+g)

private lemma SumW.scale {p : ℕ → ℕ → Prop} {f : S} (hf : SumW p f) (m : ℕ) :
    SumW p (m*f) := by
  induction m with
  | zero => simpa using (SumW.zero (p := p))
  | succ m ih => simpa [add_mul] using ih.add hf

private def Bound (k : ℕ) := SumW (fun v j => k ≤ 5*j ∧ 5*j ≤ k+2*v+2)

private lemma raise_bound {k l : ℕ} {f : S} (hf : Bound k f) (a : S) (d r : ℕ)
    (ha : a = d * (5:S)^r) (hl : l ≤ k+5) (hr : k+5 ≤ l+2*r) :
    Bound l (a*(W*f)) := by
  unfold Bound at *
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | add _ _ ih ig => rw [mul_add, mul_add]; exact ih.add ig
  | mon v j h =>
    rw [show a*(W*(5^v*W^j)) = d*(5^(v+r)*W^(j+1)) by rw [ha]; ring]
    exact (SumW.mon _ _ (by omega)).scale d

private lemma extraction_bound (k : ℕ) : Bound k (U (Z^k)) := by
  obtain ⟨a,b,c,d⟩ := initial
  have first : Bound 1 (U Z) := by
    rw [a]
    simpa [Bound] using (SumW.mon (p := fun v j => 1 ≤ 5*j ∧ 5*j ≤ 1+2*v+2) 1 1 (by decide))
  have second : Bound 2 (U (Z^2)) := by
    rw [b]
    refine SumW.add ?_ (raise_bound first 25 1 2 (by norm_num) (by decide) (by decide))
    rw [show (10:S)*W = (2:ℕ)*(5^1*W^1) by norm_num; ring]
    exact (SumW.mon 1 1 (by decide)).scale 2
  have third : Bound 3 (U (Z^3)) := by
    rw [c]
    refine SumW.add (SumW.add ?_ (raise_bound first 25 1 2 (by norm_num) (by decide) (by decide)))
      (raise_bound second 25 1 2 (by norm_num) (by decide) (by decide))
    simpa using (SumW.mon (p := fun v j => 3 ≤ 5*j ∧ 5*j ≤ 3+2*v+2) 0 1 (by decide)).scale 9
  have fourth : Bound 4 (U (Z^4)) := by
    rw [d]
    refine SumW.add (SumW.add (SumW.add ?_
      (raise_bound first 15 3 1 (by norm_num) (by decide) (by decide)))
      (raise_bound second 25 1 2 (by norm_num) (by decide) (by decide)))
      (raise_bound third 25 1 2 (by norm_num) (by decide) (by decide))
    simpa using (SumW.mon (p := fun v j => 4 ≤ 5*j ∧ 5*j ≤ 4+2*v+2) 0 1 (by decide)).scale 4
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have h : U 1 = 1 := by simpa using U_V 1
      simpa [Bound,h] using (SumW.mon (p := fun v j => 0 ≤ 5*j ∧ 5*j ≤ 0+2*v+2) 0 0 (by decide))
    | 1 => simpa using first
    | 2 => exact second
    | 3 => exact third
    | 4 => exact fourth
    | k+5 =>
      rw [recurrence]
      refine SumW.add (SumW.add (SumW.add (SumW.add ?_
        (raise_bound (ih (k+1) (by omega)) 5 1 1 (by norm_num) (by omega) (by omega)))
        (raise_bound (ih (k+2) (by omega)) 15 3 1 (by norm_num) (by omega) (by omega)))
        (raise_bound (ih (k+3) (by omega)) 25 1 2 (by norm_num) (by omega) (by omega)))
        (raise_bound (ih (k+4) (by omega)) 25 1 2 (by norm_num) (by omega) (by omega))
      rw [← one_mul (W*_)]
      exact raise_bound (ih k (by omega)) 1 1 0 (by simp) (by omega) (by omega)

-- At stage l, the coefficient of W^i is divisible by 5^(l+i-1), i ≥ 1.
private def Stage (l : ℕ) := SumW (fun v i => 1 ≤ i ∧ l+i ≤ v+1)

private lemma lower_bound {l i v e : ℕ} (hi : 1 ≤ i) (hv : l+i ≤ v+1) (he : e ≤ 1)
    {f : S} (hf : Bound (6*i+e) f) :
    ∃ g, Stage (l+1) g ∧ 5^v*f = W^i*g := by
  unfold Bound at hf
  induction hf with
  | zero => exact ⟨0,.zero,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha,ea⟩ := ha
    obtain ⟨b,hb,eb⟩ := hb
    exact ⟨a+b,.add ha hb,by rw [mul_add, mul_add, ea, eb]⟩
  | mon w j h =>
    refine ⟨_, SumW.mon (v+w) (j-i) (by omega), ?_⟩
    rw [pow_add, ← mul_assoc, mul_left_comm (W^i), ← pow_add W, Nat.add_sub_of_le (by omega)]

private lemma W_ne : W ≠ 0 := by
  have h : V E * V P = 1 := by rw [← map_mul, EP, map_one]
  exact mul_ne_zero (mul_ne_zero X_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one h)))
    (pow_ne_zero _ (right_ne_zero_of_mul_eq_one EP))

private lemma stage_step {l : ℕ} {f : S} (hf : Stage l f) (e : ℕ) (he : e ≤ 1) :
    Stage (l+1) (U (Z^e*f)) := by
  unfold Stage at hf
  induction hf with
  | zero => rw [mul_zero, map_zero]; exact .zero
  | add _ _ ha hb => rw [mul_add, map_add]; exact .add ha hb
  | mon v i h =>
    obtain ⟨g,hg,eq⟩ := lower_bound h.1 h.2 he (extraction_bound (6*i+e))
    have hu : U (Z^(6*i+e)) = W^i*U (Z^e*W^i) := by
      rw [pow_add, pow_mul, Z_six, mul_pow, ← map_pow, mul_assoc, mul_comm (W^i), U_mul]
    have hv (a : S) : U (5^v*a) = 5^v*U a := by simpa using U_const (5^v) a
    have eg : U (Z^e*(5^v*W^i)) = g := by
      apply mul_left_cancel₀ (pow_ne_zero i W_ne)
      rw [mul_left_comm (Z^e), hv, mul_left_comm (W^i), ← hu, eq]
    rwa [eg]

private def progression : ℕ → S
  | 0 => 1
  | k+1 => U (U (Z*progression k))

private lemma progression_stage (k : ℕ) (hk : 0 < k) :
    Stage (k+k) (progression k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h : Stage (k+k+1) (U (Z*progression k)) := by
      by_cases he : k = 0
      · subst k
        rw [progression, mul_one, initial.1]
        simpa [Stage] using
          (SumW.mon (p := fun v i => 1 ≤ i ∧ 1+i ≤ v+1) 1 1 (by decide))
      · simpa using stage_step (ih (by omega)) 1 (by decide)
    rw [progression, show k+1+(k+1) = k+k+1+1 by omega]
    simpa using stage_step h 0 (by decide)

private lemma stage_dvd {l : ℕ} {f : S} (h : Stage l f) : (5:S)^l ∣ f := by
  unfold Stage at h
  induction h with
  | zero => exact dvd_zero _
  | add _ _ ha hb => exact dvd_add ha hb
  | mon v i h => exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private lemma progression_step (k : ℕ) :
    P * progression (k+1) = U (U (X * (P * progression k))) := by
  have h : V (V P) * V (V E) = 1 := by rw [← map_mul, ← map_mul, PE, map_one, map_one]
  have eq : X * (P * progression k) = V (V P) * (Z * progression k) := by
    rw [Z, B]
    linear_combination -X*P*progression k*h
  rw [eq, U_mul, U_mul, progression]

private lemma progression_coeff (k n : ℕ) (hn : 0 < n) :
    coeff n (P * progression k) = ch05PartitionZ
      ((5 : ℤ) ^ (k+k) * n - (((5 ^ (k+k) - 1) / 24 : ℕ) : ℤ)) := by
  induction k generalizing n with
  | zero => simp [progression, ch05PartitionZ, partition_coeff]
  | succ k ih =>
    rw [progression_step, coeff_U, coeff_U, show 5*(5*n) = 25*n-1+1 by omega,
      coeff_succ_X_mul, ih _ (by omega)]
    congr 1
    have shift : (5^(k+1+(k+1))-1)/24 = 5^(k+k)+(5^(k+k)-1)/24 := by
      rw [show k+1+(k+1) = k+k+2 by omega, pow_add]
      have : 0 < 5^(k+k) := by positivity
      norm_num
      omega
    rw [shift, show k+1+(k+1) = k+k+2 by omega, pow_add, Int.natCast_sub (by omega)]
    push_cast
    ring

theorem solution(l n : ℕ) (hl : 0 < l) (hp : Even l) (hn : 0 < n) :
    (5 : ℤ) ^ l ∣ ch05PartitionZ
      ((5 : ℤ) ^ l * n - (((5 ^ l - 1) / 24 : ℕ) : ℤ)) := by
  obtain ⟨k,rfl⟩ := hp
  rw [← progression_coeff k n hn]
  obtain ⟨g,hg⟩ := dvd_mul_of_dvd_right (stage_dvd (progression_stage k (by omega))) P
  refine ⟨coeff n g, ?_⟩
  rw [hg, show (5:S)^(k+k) = C ((5:ℤ)^(k+k)) by rw [map_pow, map_ofNat], coeff_C_mul]
