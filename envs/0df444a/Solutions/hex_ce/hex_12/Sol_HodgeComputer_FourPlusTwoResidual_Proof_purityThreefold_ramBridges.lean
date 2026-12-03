-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramBridges
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:51:40.751857+00:00
-- url     : https://prove2.me/submissions/6e99145d-d489-426f-94f6-92d3440a7e05

import Definitions.hex_d3.hex_d4.Def_HodgeComputerFPT_PurityThreefold_Ramified
import Mathlib.Algebra.Squarefree.Basic

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamifiedHelpers

variable {K : Type u}

/-- Over a char-0 field `F`, any nonzero `h : F[X]` and arbitrary `g : F[X]` admit monic coprime
factors `d₁, q₁` of the squarefree part of `h` such that `d₁ ∣ g`, `IsCoprime q₁ g`,
`(d₁ * q₁) ∣ h`, and `h ∣ (d₁ * q₁) ^ N`. -/
lemma sqfree_gcd_split {F : Type u} [Field F] [CharZero F] {h : F[X]} (hh : h ≠ 0) (g : F[X]) :
    ∃ (d₁ q₁ : F[X]) (N : ℕ), d₁.Monic ∧ q₁.Monic ∧ IsCoprime d₁ q₁ ∧ IsCoprime q₁ g ∧
      d₁ ∣ g ∧ (d₁ * q₁) ∣ h ∧ h ∣ (d₁ * q₁) ^ N := by
  classical
  obtain ⟨r, N, hr_mon, hr_cop, hr_dvd, hh_dvd, _⟩ := exists_sqfreePart h hh
  have hr_ne : r ≠ 0 := hr_mon.ne_zero
  have hr_sqf : Squarefree r := by
    intro x hx
    have hxd : x ∣ r.derivative := by
      obtain ⟨q, hq⟩ := hx
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left x _) (dvd_mul_right x _)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right x x) _)
    have hxr : x ∣ r := (dvd_mul_right x x).trans hx
    obtain ⟨u, v, huv⟩ := hr_cop
    exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hxr u)
      (dvd_mul_of_dvd_right hxd v))
  let d₀ := EuclideanDomain.gcd r g
  have hd₀_ne : d₀ ≠ 0 := fun h0 => hr_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left r g))
  let d₁ : F[X] := normalize d₀
  have hd₁_mon : d₁.Monic := Polynomial.monic_normalize hd₀_ne
  have hd₁_assoc : Associated d₀ d₁ := associated_normalize d₀
  have hd₁_dvd_r : d₁ ∣ r := hd₁_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left r g)
  have hd₁_dvd_g : d₁ ∣ g := hd₁_assoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right r g)
  obtain ⟨q₁, hq₁⟩ := hd₁_dvd_r
  have hq₁_mon : q₁.Monic := by
    have hlc : d₁.leadingCoeff * q₁.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hq₁, hr_mon.leadingCoeff]
    rw [hd₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have hcop_of_unit : ∀ x y : F[X], IsUnit (EuclideanDomain.gcd x y) → IsCoprime x y := by
    intro x y hu
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA x y, (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB x y, ?_⟩
    calc (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA x y * x +
            (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB x y * y
        = (u⁻¹ : F[X]ˣ) * (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
      _ = (u⁻¹ : F[X]ˣ) * (u : F[X]) := by rw [← EuclideanDomain.gcd_eq_gcd_ab, hu_eq]
      _ = 1 := Units.inv_mul u
  have hcop_dq : IsCoprime d₁ q₁ := by
    refine hcop_of_unit d₁ q₁ (hr_sqf (EuclideanDomain.gcd d₁ q₁) ?_)
    rw [hq₁]
    exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left d₁ q₁) (EuclideanDomain.gcd_dvd_right d₁ q₁)
  have hcop_qg : IsCoprime q₁ g := by
    refine hcop_of_unit q₁ g ?_
    let c := EuclideanDomain.gcd q₁ g
    have hc_q : c ∣ q₁ := EuclideanDomain.gcd_dvd_left q₁ g
    have hc_g : c ∣ g := EuclideanDomain.gcd_dvd_right q₁ g
    have hc_r : c ∣ r := hc_q.trans (hq₁ ▸ dvd_mul_left q₁ d₁)
    have hc_d₀ : c ∣ d₀ := EuclideanDomain.dvd_gcd hc_r hc_g
    have hc_d₁ : c ∣ d₁ := hc_d₀.trans hd₁_assoc.dvd
    refine hr_sqf c ?_
    rw [hq₁]
    exact mul_dvd_mul hc_d₁ hc_q
  refine ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_dvd_g, ?_, ?_⟩
  · rwa [← hq₁]
  · rwa [← hq₁]

/-- General length-3 permutable regularity criterion: if all three pairs `![a, b]`, `![a, c]`,
`![b, c]` are permutably regular and `c` is regular modulo `(a, b)`, then `![a, b, c]` is
permutably regular in any commutative ring `A`. -/
theorem IsPermRegular.of_three_pairs {A : Type u} [CommRing A] {a b c : A}
    (hab : IsPermRegular A ![a, b]) (hac : IsPermRegular A ![a, c])
    (hbc : IsPermRegular A ![b, c])
    (hc : ∀ z u v : A, c * z = u * a + v * b → ∃ w₁ w₂ : A, z = w₁ * a + w₂ * b) :
    IsPermRegular A ![a, b, c] := by
  have hc' : ∀ z : A, c * z ∈ Ideal.span {a, b} → z ∈ Ideal.span {a, b} := fun z hz => by
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
    obtain ⟨w₁, w₂, hw⟩ := hc z u v huv.symm
    exact Ideal.mem_span_pair.mpr ⟨w₁, w₂, hw.symm⟩
  have ha0 : ∀ x, a * x = 0 → x = 0 := fun x hx => by
    have h := hab ∅ 0 (by simp) x (by simp [hx])
    simpa using h
  have hb0 : ∀ x, b * x = 0 → x = 0 := fun x hx => by
    have h := hab ∅ 1 (by simp) x (by simp [hx])
    simpa using h
  have hc0 : ∀ x, c * x = 0 → x = 0 := fun x hx => by
    have h := hac ∅ 1 (by simp) x (by simp [hx])
    simpa using h
  have hab1 : ∀ x, a * x ∈ Ideal.span {b} → x ∈ Ideal.span {b} := fun x hx => by
    have h := hab {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hba1 : ∀ x, b * x ∈ Ideal.span {a} → x ∈ Ideal.span {a} := fun x hx => by
    have h := hab {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  have hac1 : ∀ x, a * x ∈ Ideal.span {c} → x ∈ Ideal.span {c} := fun x hx => by
    have h := hac {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hca1 : ∀ x, c * x ∈ Ideal.span {a} → x ∈ Ideal.span {a} := fun x hx => by
    have h := hac {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  have hbc1 : ∀ x, b * x ∈ Ideal.span {c} → x ∈ Ideal.span {c} := fun x hx => by
    have h := hbc {1} 0 (by decide) x (by simpa using hx)
    simpa using h
  have hcb1 : ∀ x, c * x ∈ Ideal.span {b} → x ∈ Ideal.span {b} := fun x hx => by
    have h := hbc {0} 1 (by decide) x (by simpa using hx)
    simpa using h
  intro S i hi x hx
  fin_cases i
  · -- `i = 0`, `t 0 = a`, so `0 ∉ S`.
    have hi0 : (0 : Fin 3) ∉ S := hi
    change a * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {1, 2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) = {b, c} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢
      rw [Ideal.mem_span_pair] at hx ⊢
      obtain ⟨y, z, hyz⟩ := hx
      have hcz : c * z ∈ Ideal.span {a, b} := by
        rw [Ideal.mem_span_pair]
        exact ⟨x, -y, by linear_combination -hyz⟩
      obtain ⟨z₁, z₂, hz⟩ := Ideal.mem_span_pair.mp (hc' z hcz)
      have hax : a * (x - z₁ * c) ∈ Ideal.span {b} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨y + z₂ * c, by linear_combination -hyz - c * hz⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hab1 _ hax)
      exact ⟨w, z₁, by linear_combination -hw⟩
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hab1 x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have himg : (![a, b, c] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {c} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hac1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact ha0 x hx
  · -- `i = 1`, `t 1 = b`, so `1 ∉ S`.
    have hi1 : (1 : Fin 3) ∉ S := hi
    change b * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {0, 2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) = {a, c} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢
      rw [Ideal.mem_span_pair] at hx ⊢
      obtain ⟨y, z, hyz⟩ := hx
      have hcz : c * z ∈ Ideal.span {a, b} := by
        rw [Ideal.mem_span_pair]
        exact ⟨-y, x, by linear_combination -hyz⟩
      obtain ⟨z₁, z₂, hz⟩ := Ideal.mem_span_pair.mp (hc' z hcz)
      have hbx : b * (x - z₂ * c) ∈ Ideal.span {a} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨y + z₁ * c, by linear_combination -hyz - c * hz⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hba1 _ hbx)
      exact ⟨w, z₂, by linear_combination -hw⟩
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hba1 x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have himg : (![a, b, c] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {c} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hbc1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact hb0 x hx
  · -- `i = 2`, `t 2 = c`, so `2 ∉ S`.
    have hi2 : (2 : Fin 3) ∉ S := hi
    change c * x ∈ Ideal.span (![a, b, c] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
    · have hS : S = {0, 1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) = {a, b} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hc' x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hca1 x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have himg : (![a, b, c] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by
        ext z; simp [Fin.isValue, eq_comm]
      rw [himg] at hx ⊢; exact hcb1 x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS; simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact hc0 x hx

/-- `Polynomial.C r` is prime in `A[X]` whenever `r` is irreducible in a UFD `A`. -/
lemma prime_C_of_irreducible {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {r : A} (hr : Irreducible r) : Prime (Polynomial.C r : A[X]) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => hr.not_isUnit (Polynomial.isUnit_C.mp hu), fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h0 => hr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hpq, h0, zero_mul]))
  have hq0 : q ≠ 0 := fun h0 => hr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hpq, h0, mul_zero]))
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, Polynomial.natDegree_C]
  have hp_deg : p.natDegree = 0 := by omega
  have hq_deg : q.natDegree = 0 := by omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hr_eq : r = p.coeff 0 * q.coeff 0 := by
    apply Polynomial.C_injective
    rw [map_mul, ← hpC, ← hqC, hpq]
  rcases hr.isUnit_or_isUnit hr_eq with hu | hv
  · exact Or.inl (hpC ▸ hu.map Polynomial.C)
  · exact Or.inr (hqC ▸ hv.map Polynomial.C)

lemma isRelPrime_of_prime_not_dvd {A : Type u} [CommMonoidWithZero A] [IsCancelMulZero A]
    {p x : A} (hp : Prime p) (hndvd : ¬p ∣ x) : IsRelPrime p x := by
  intro d hdp hdx
  obtain ⟨q, hq⟩ := hdp
  rcases hp.irreducible.isUnit_or_isUnit hq with hd | hq_u
  · exact hd
  · exfalso; apply hndvd
    obtain ⟨u, hu⟩ := hq_u
    have hpd : p ∣ d := ⟨(u⁻¹ : Aˣ), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hpd.trans hdx

/-- A monic polynomial `b₀ : Poly2 K` whose reduction modulo a monic irreducible `a₀ : Poly1 K`
is irreducible in `K₁[X]` is itself irreducible in `Poly2 K`. -/
lemma irreducible_poly2_of_monic_map_irreducible {K K₁ : Type u} [Field K] [Field K₁]
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (π₁ : Poly1 K →+* K₁)
    (hb₀_irr : Irreducible (b₀.map π₁)) : Irreducible b₀ := by
  refine ⟨fun hu => hb₀_irr.not_isUnit (hu.map (Polynomial.mapRingHom π₁)), fun u v huv => ?_⟩
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hb₀_mon.leadingCoeff]
  have hu_lc : IsUnit u.leadingCoeff := isUnit_of_mul_isUnit_left (hlc.symm ▸ isUnit_one)
  have hv_lc : IsUnit v.leadingCoeff := isUnit_of_mul_isUnit_right (hlc.symm ▸ isUnit_one)
  have hmap : b₀.map π₁ = u.map π₁ * v.map π₁ := by rw [huv, Polynomial.map_mul]
  have hdeg_u : (u.map π₁).natDegree = u.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map]; exact (hu_lc.map π₁).ne_zero))
  have hdeg_v : (v.map π₁).natDegree = v.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map]; exact (hv_lc.map π₁).ne_zero))
  rcases hb₀_irr.isUnit_or_isUnit hmap with hu | hv
  · have hd0 : u.natDegree = 0 := by rw [← hdeg_u]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
    have huC : u = Polynomial.C u.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact Or.inl (huC ▸ hu_lc.map Polynomial.C)
  · have hd0 : v.natDegree = 0 := by rw [← hdeg_v]; exact Polynomial.natDegree_eq_zero_of_isUnit hv
    have hvC : v = Polynomial.C v.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact Or.inr (hvC ▸ hv_lc.map Polynomial.C)

/-- Level-0 lifting over an opaque residue field `K₂ ≅ Poly2 K ⧸ (C a₀, b₀)` without constructing
any `Ideal (Poly3 K)`. -/
lemma lift_poly3_level0 {K K₂ : Type u} [Field K] [CommRing K₂]
    {a₀ : Poly1 K} {b₀ : Poly2 K}
    (π₂ : Poly2 K →+* K₂) (hπ₂_surj : Function.Surjective π₂)
    (hker₂ : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b₀})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map π₂ ∈ Ideal.span (Set.range fun i => (hs i).map π₂)) :
    ∃ (W₁ W₂ : Poly3 K) (U : Fin m → Poly3 K),
      target = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ + ∑ i : Fin m, U i * hs i := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨e, he⟩ := hmem
  have hsurj : Function.Surjective (Polynomial.mapRingHom π₂) :=
    Polynomial.map_surjective π₂ hπ₂_surj
  have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K, U.map π₂ = e i := fun i => hsurj (e i)
  choose U hU using hU_ex
  let diff : Poly3 K := target - ∑ i : Fin m, U i * hs i
  have hdiff0 : diff.map π₂ = 0 := by
    dsimp only [diff]
    rw [Polynomial.map_sub, Polynomial.map_sum, sub_eq_zero, ← he]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.map_mul, hU i]
  have hcoeff : ∀ n : ℕ, ∃ w₁ w₂ : Poly2 K,
      diff.coeff n = w₁ * Polynomial.C a₀ + w₂ * b₀ := fun n => by
    have hn : (diff.map π₂).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₂, Ideal.mem_span_pair] at hn
    obtain ⟨w₁, w₂, hw⟩ := hn
    exact ⟨w₁, w₂, hw.symm⟩
  choose w₁ w₂ hw using hcoeff
  let W₁ : Poly3 K := ∑ n ∈ diff.support, Polynomial.monomial n (w₁ n)
  let W₂ : Poly3 K := ∑ n ∈ diff.support, Polynomial.monomial n (w₂ n)
  have hdiff_eq : diff = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ := by
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    have h1 : W₁.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (w₁ i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    have h2 : W₂.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (w₂ i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [h1, h2]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' diff.support n, Finset.sum_ite_eq' diff.support n]
    by_cases hn : n ∈ diff.support
    · simp only [hn, ↓reduceIte, hw n]
    · simp only [hn, ↓reduceIte, zero_mul, add_zero, Polynomial.notMem_support_iff.mp hn]
  refine ⟨W₁, W₂, U, ?_⟩
  dsimp only [diff] at hdiff_eq
  calc target = (target - ∑ i : Fin m, U i * hs i) + ∑ i : Fin m, U i * hs i := by ring
    _ = W₁ * Polynomial.C (Polynomial.C a₀) + W₂ * Polynomial.C b₀ + ∑ i : Fin m, U i * hs i :=
        congrArg (· + _) hdiff_eq

end RamifiedHelpers

section RamBridgesProof

variable {K : Type u} [Field K] [CharZero K]

theorem RamifiedPoly3Data.vanish_y0_y1_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} {b₀ : Poly2 K}
    (hreg3 : IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h])
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb₀' : IsUnit (D.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R
      ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] 4 := by
  have hsnoc : finSnoc ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] h =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, h] := by
    funext i; fin_cases i <;> rfl
  have hreg : IsPermRegular R
      ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] (hsnoc ▸ hreg3)
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] j))
        (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  let v : Fin 3 → KaehlerDifferential K R :=
    fun i => KaehlerDifferential.D K R
      (![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] i)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       D.φ (Polynomial.C (poly2Deriv0 b₀)), D.φ (Polynomial.C b₀.derivative), 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact ha₀'
    · exact hb₀'
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • D.omegaBasis j := fun i => by
    rw [Fin.sum_univ_three]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))) = _
      rw [kaehlerD_poly1, D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat, poly3Y0]
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C b₀)) = _
      rw [kaehlerD_poly2, D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat, poly3Y0, poly3Y1]
    · change KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) = _
      rw [D.omegaBasis_apply 0, D.omegaBasis_apply 1, D.omegaBasis_apply 2]
      simp [mat]
  let b3 := basis_of_lowerTriangular D.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 3 ⊕ Fin 0) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 3) (n := 0)).symm
  have hb : ∀ i : Fin 3, b (Sum.inl i) = KaehlerDifferential.D K R
      (![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 1
    · change b (Sum.inl 2) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply D.omegaBasis v mat htri hdiag hv 2
  exact (SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C (Polynomial.C a₀)), D.φ (Polynomial.C b₀), D.ψ CyclicAffine3.uGen]
    hreg b hb).mono (by norm_num)

/-- **Ramified Smooth-CI Bridge 2 (`V(C (C a₀), u)`):** codim-2 smooth CI in `![dy₀, du, dy₁]`
vanishing below degree `4`. -/
theorem RamifiedPoly3Data.vanish_y0_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C (Polynomial.C a₀)) h)
    (ha₀' : IsUnit (D.φ (Polynomial.C (Polynomial.C a₀.derivative)))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] 4 := by
  have hreg2 : IsPermRegular (Poly3 K) (finSnoc ![Polynomial.C (Polynomial.C a₀)] h) := by
    have hsn : finSnoc ![Polynomial.C (Polynomial.C a₀)] h = ![Polynomial.C (Polynomial.C a₀), h] := by
      funext i; fin_cases i <;> rfl
    rw [hsn]
    exact IsPermRegular.of_isRelPrime (Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr ha₀)) hh hrel
  have hreg : IsPermRegular R ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C (Polynomial.C a₀)] hreg2
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C (Polynomial.C a₀)] j)) (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  let e : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    D.omegaBasis.reindex (Equiv.swap (1 : Fin 3) 2)
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen),
      KaehlerDifferential.D K R (D.φ (poly3Y1 K))]
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       0, 1, 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact ha₀'
    · exact isUnit_one
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • e j := fun i => by
    rw [Fin.sum_univ_three]
    have he0 : e 0 = KaehlerDifferential.D K R (D.φ (poly3Y0 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 0
    have he1 : e 1 = KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 2
    have he2 : e 2 = KaehlerDifferential.D K R (D.φ (poly3Y1 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 1
    rw [he0, he1, he2]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C (Polynomial.C a₀))) = _
      rw [kaehlerD_poly1]; simp [mat]
    · simp [v, mat]
    · simp [v, mat]
  let b3 := basis_of_lowerTriangular e v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ i : Fin 2, b (Sum.inl i) =
      KaehlerDifferential.D K R (![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply e v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_lowerTriangular_apply e v mat htri hdiag hv 1
  exact SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C (Polynomial.C a₀)), D.ψ CyclicAffine3.uGen] hreg b hb

/-- **Ramified Smooth-CI Bridge 3 (`V(C P, u)`):** codim-2 smooth CI in `![dy₁, du, dy₀]`
vanishing below degree `4`. -/
theorem RamifiedPoly3Data.vanish_y1_u {R : Type u} [CommRing R] [Algebra K R] {h : Poly3 K}
    (D : RamifiedPoly3Data K R h) {P : Poly2 K} (hP : P ≠ 0) (hh : h ≠ 0)
    (hrel : IsRelPrime (Polynomial.C P) h)
    (hP' : IsUnit (D.φ (Polynomial.C P.derivative))) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] 4 := by
  have hreg2 : IsPermRegular (Poly3 K) (finSnoc ![Polynomial.C P] h) := by
    have hsn : finSnoc ![Polynomial.C P] h = ![Polynomial.C P, h] := by
      funext i; fin_cases i <;> rfl
    rw [hsn]
    exact IsPermRegular.of_isRelPrime (Polynomial.C_ne_zero.mpr hP) hh hrel
  have hreg : IsPermRegular R ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] := by
    have h0 := D.perm_reg_u_one ![Polynomial.C P] hreg2
    have h1 : finSnoc (fun j => D.φ (![Polynomial.C P] j)) (D.ψ CyclicAffine3.uGen) =
        ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] := by
      funext i; fin_cases i <;> rfl
    rwa [h1] at h0
  -- Cyclic shift `e 0 = dy₁`, `e 1 = du`, `e 2 = dy₀`.
  let perm : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  let e : Module.Basis (Fin 3) R (KaehlerDifferential K R) := D.omegaBasis.reindex perm
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (D.φ (Polynomial.C P)),
      KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen),
      KaehlerDifferential.D K R (D.φ (poly3Y0 K))]
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![D.φ (Polynomial.C P.derivative), 0, D.φ (Polynomial.C (poly2Deriv0 P));
       0, 1, 0;
       0, 0, 1]
  have htri : ∀ i j : Fin 3, j < i → mat i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := fun i => by
    fin_cases i
    · exact hP'
    · exact isUnit_one
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • e j := fun i => by
    rw [Fin.sum_univ_three]
    have he0 : e 0 = KaehlerDifferential.D K R (D.φ (poly3Y1 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 1
    have he1 : e 1 = KaehlerDifferential.D K R (D.ψ CyclicAffine3.uGen) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 2
    have he2 : e 2 = KaehlerDifferential.D K R (D.φ (poly3Y0 K)) := by
      rw [Module.Basis.reindex_apply]; exact D.omegaBasis_apply 0
    rw [he0, he1, he2]
    fin_cases i
    · change KaehlerDifferential.D K R (D.φ (Polynomial.C P)) = _
      rw [kaehlerD_poly2]; simp [mat, add_comm]
    · simp [v, mat]
    · simp [v, mat]
  let b3 := basis_of_upperTriangular e v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ i : Fin 2, b (Sum.inl i) =
      KaehlerDifferential.D K R (![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] i) := by
    intro i; fin_cases i
    · change b (Sum.inl 0) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_upperTriangular_apply e v mat htri hdiag hv 0
    · change b (Sum.inl 1) = _; rw [Module.Basis.reindex_apply]
      exact basis_of_upperTriangular_apply e v mat htri hdiag hv 1
  exact SpecSupportVanishes.of_permRegular
    ![D.φ (Polynomial.C P), D.ψ CyclicAffine3.uGen] hreg b hb

end RamBridgesProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamBridgesBundle.{u} where
  sqfree_gcd_split := FptCech.sqfree_gcd_split
  IsPermRegular_of_three_pairs := FptCech.IsPermRegular.of_three_pairs
  prime_C_of_irreducible := FptCech.prime_C_of_irreducible
  isRelPrime_of_prime_not_dvd := FptCech.isRelPrime_of_prime_not_dvd
  irreducible_poly2_of_monic_map_irreducible := FptCech.irreducible_poly2_of_monic_map_irreducible
  lift_poly3_level0 := FptCech.lift_poly3_level0
  vanish_y0_y1_u := FptCech.RamifiedPoly3Data.vanish_y0_y1_u
  vanish_y0_u := FptCech.RamifiedPoly3Data.vanish_y0_u
  vanish_y1_u := FptCech.RamifiedPoly3Data.vanish_y1_u
