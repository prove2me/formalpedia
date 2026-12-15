-- Prove2me | solution 1 for SimpleOmega94.local_conc_step11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T01:49:03.923224+00:00
-- url     : https://prove2.me/submissions/b4eec806-7ea0-402f-a5c8-970a0ffd60fc

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
import Theorems.hex_8e.hex_ce.Thm_SimpleOmega94_local_conc_step8
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep11

/-! ## Section 1: Partial fractions, Frobenius `powExpand`, and single-species Laurent engine -/

private lemma natDegree_sum_lt_of_forall_lt {R : Type} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) (hd : 0 < d)
    (h : ∀ i ∈ s, (f i).natDegree < d) :
    (∑ i ∈ s, f i).natDegree < d := by
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)


private lemma list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] :
    ∀ (l : List M), l.sum = ∑ i : Fin l.length, l.get i
  | [] => by simp
  | a :: rest => by
    rw [List.sum_cons]
    change a + rest.sum = ∑ i : Fin (rest.length + 1), (a :: rest).get i
    rw [Fin.sum_univ_succ]
    congr 1
    exact list_sum_eq_fin_sum rest

private lemma finset_sum_eq_sort_sum {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    ∑ x ∈ s, f x = ((s.sort (· ≤ ·)).map f).sum := by
  change (Multiset.map f s.val).sum = (List.map f (s.sort (· ≤ ·))).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]

private lemma poly_coe_prod {K ι : Type} [CommRing K] (s : Finset ι) (f : ι → Polynomial K) :
    ((∏ i ∈ s, f i : Polynomial K) : PowerSeries K) = ∏ i ∈ s, (f i : PowerSeries K) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s


private lemma charP_of_algebra_zmod (p : ℕ) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K] : CharP K p := by
  refine ⟨fun n => ?_⟩
  have h1 : (n : K) = algebraMap (ZMod p) K (n : ZMod p) := by simp
  rw [h1, map_eq_zero_iff (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective]
  exact ZMod.natCast_eq_zero_iff n p

private def frobPowHom (R : Type) [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] :
    ℕ → (R →+* R)
  | 0 => RingHom.id R
  | e + 1 => (frobenius R p).comp (frobPowHom R p e)

private lemma frobPowHom_apply {R : Type} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] :
    ∀ (e : ℕ) (x : R), frobPowHom R p e x = x ^ (p ^ e)
  | 0, x => by simp [frobPowHom]
  | e + 1, x => by
    simp only [frobPowHom, RingHom.comp_apply, frobenius_def, frobPowHom_apply p e x, ← pow_mul,
      pow_succ]

private lemma cauchyPairEntry_map_ringHom {K L : Type} [Field K] [Field L] {k : ℕ}
    (φ : K →+* L) (z : Fin k → K) (a b : Fin k × ℕ) :
    φ (cauchyPairEntry z a b) = cauchyPairEntry (φ ∘ z) a b := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h : a.1 = b.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases hz : z a.1 = z b.1
    · simp [hz]
    · have hz' : φ (z a.1) ≠ φ (z b.1) := fun heq => hz (φ.injective heq)
      simp only [Function.comp_apply, hz, hz', ↓reduceIte]
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow, map_inv₀, map_sub]


private lemma isCoprime_X_sub_C {K : Type} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
        rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma partial_fraction_decomp {K : Type} [Field K] :
    ∀ (n : ℕ) (a : Fin n → K), Function.Injective a →
      ∀ (π : Fin n → ℕ) (P : Polynomial K),
        (P = 0 ∨ P.natDegree < ∑ i : Fin n, π i) →
        ∃ R : Fin n → Polynomial K,
          (∀ i : Fin n, (π i = 0 → R i = 0) ∧ (0 < π i → (R i).natDegree < π i)) ∧
          P = ∑ i : Fin n, R i *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ (π j) := by
  intro n
  induction n with
  | zero =>
    intro a _ π P hP
    have hP0 : P = 0 := by
      rcases hP with rfl | hlt
      · rfl
      · simp at hlt
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hP0]⟩
  | succ n ih =>
    intro a ha π P hP
    let Q0 : Polynomial K := (Polynomial.X - Polynomial.C (a 0)) ^ (π 0)
    let Qr : Polynomial K := ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j.succ)) ^ (π j.succ)
    have hQ0_mon : Q0.Monic := (Polynomial.monic_X_sub_C (a 0)).pow (π 0)
    have hQr_mon : Qr.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      (Polynomial.monic_X_sub_C (a j.succ)).pow (π j.succ)
    have hQ0_deg : Q0.natDegree = π 0 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hQr_deg : Qr.natDegree = ∑ j : Fin n, π j.succ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ =>
        (Polynomial.monic_X_sub_C (a j.succ)).pow (π j.succ)]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hcop : IsCoprime Q0 Qr := by
      refine IsCoprime.prod_right fun j _ => ?_
      have hne : a 0 ≠ a j.succ := fun heq => Fin.succ_ne_zero j (ha heq).symm
      exact ((isCoprime_X_sub_C hne).pow_left).pow_right
    obtain ⟨u, v, huv⟩ := hcop
    let R0 : Polynomial K := (P * v) %ₘ Q0
    let q0 : Polynomial K := (P * v) /ₘ Q0
    have hdiv_eq : P * v = R0 + Q0 * q0 := by
      have := Polynomial.modByMonic_add_div (P * v) Q0
      exact this.symm
    let Prest : Polynomial K := P * u + q0 * Qr
    have hP_split : P = R0 * Qr + Prest * Q0 := by
      calc
        P = P * (u * Q0 + v * Qr) := by rw [huv, mul_one]
        _ = (P * v) * Qr + (P * u) * Q0 := by ring
        _ = (R0 + Q0 * q0) * Qr + (P * u) * Q0 := by rw [hdiv_eq]
        _ = R0 * Qr + Prest * Q0 := by dsimp only [Prest]; ring
    have hR0_spec : (π 0 = 0 → R0 = 0) ∧ (0 < π 0 → R0.natDegree < π 0) := by
      constructor
      · intro h0
        have hQ0_1 : Q0 = 1 := by simp [Q0, h0]
        dsimp only [R0]; rw [hQ0_1, Polynomial.modByMonic_one]
      · intro hpos
        have hdeg_lt := Polynomial.degree_modByMonic_lt (P * v) hQ0_mon
        by_cases hR0z : R0 = 0
        · rw [hR0z, Polynomial.natDegree_zero]; exact hpos
        · have := (Polynomial.natDegree_lt_natDegree_iff hR0z).mpr hdeg_lt
          rwa [hQ0_deg] at this
    have hPrest_deg : Prest = 0 ∨ Prest.natDegree < ∑ j : Fin n, π j.succ := by
      by_cases hPr0 : Prest = 0
      · exact Or.inl hPr0
      · right
        have hsum_all : ∑ i : Fin (n + 1), π i = π 0 + ∑ j : Fin n, π j.succ := Fin.sum_univ_succ π
        have hsub : Prest * Q0 = P - R0 * Qr := by
          linear_combination -hP_split
        have hP_lt : P.natDegree < π 0 + ∑ j : Fin n, π j.succ ∨ P = 0 := by
          rcases hP with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl (by omega)
        have hR0Qr_lt : (R0 * Qr).natDegree < π 0 + ∑ j : Fin n, π j.succ ∨ R0 * Qr = 0 := by
          by_cases hR0z : R0 = 0
          · exact Or.inr (by simp [hR0z])
          · left
            have hπ0_pos : 0 < π 0 := Nat.pos_of_ne_zero fun h0 => hR0z (hR0_spec.1 h0)
            rw [Polynomial.natDegree_mul hR0z hQr_mon.ne_zero, hQr_deg]
            have := hR0_spec.2 hπ0_pos; omega
        have hPrQ_lt : (Prest * Q0).natDegree < π 0 + ∑ j : Fin n, π j.succ := by
          rw [hsub]
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le P (R0 * Qr)) ?_
          rw [max_lt_iff]
          constructor
          · rcases hP_lt with hlt | rfl
            · exact hlt
            · rw [Polynomial.natDegree_zero]
              rcases hR0Qr_lt with hlt' | h0'
              · omega
              · rw [h0', sub_zero] at hsub
                exact (mul_ne_zero hPr0 hQ0_mon.ne_zero hsub).elim
          · rcases hR0Qr_lt with hlt | h0'
            · exact hlt
            · rw [h0', Polynomial.natDegree_zero]
              rcases hP_lt with hlt' | rfl
              · omega
              · rw [h0', sub_zero] at hsub
                exact (mul_ne_zero hPr0 hQ0_mon.ne_zero hsub).elim
        rw [Polynomial.natDegree_mul hPr0 hQ0_mon.ne_zero, hQ0_deg] at hPrQ_lt
        omega
    obtain ⟨Rrest, hRrest_spec, hRrest_eq⟩ :=
      ih (fun j => a j.succ) (ha.comp (Fin.succ_injective n)) (fun j => π j.succ) Prest hPrest_deg
    refine ⟨Fin.cases R0 Rrest, fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact hR0_spec
      | succ j => exact hRrest_spec j
    · rw [Fin.sum_univ_succ, hP_split, hRrest_eq, Finset.sum_mul]
      congr 1
      · simp only [Fin.cases_zero]
        congr 1
        dsimp only [Qr]
        have her0 : (Finset.univ.erase (0 : Fin (n + 1))) = Finset.univ.image Fin.succ := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          cases i using Fin.cases with
          | zero => simp
          | succ j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => Fin.succ_ne_zero j⟩
        rw [her0, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.cases_succ]
        rw [mul_assoc]
        congr 1
        have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase j.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem, mul_comm Q0]
        congr 1
        have herj : (Finset.univ.erase j.succ).erase (0 : Fin (n + 1)) =
            (Finset.univ.erase j).image Fin.succ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
          cases i using Fin.cases with
          | zero => simp
          | succ k =>
            constructor
            · rintro ⟨_, hne⟩
              exact ⟨k, fun h => hne (congrArg Fin.succ h), rfl⟩
            · rintro ⟨k', hne, heq⟩
              have hkk' : k' = k := Fin.succ_injective n heq
              subst hkk'
              exact ⟨Fin.succ_ne_zero k', fun h => hne (Fin.succ_injective n h)⟩
        rw [herj, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h)]

private lemma poly_comp_X_add_C_top_coeff {K : Type} [Field K]
    (R : Polynomial K) (c : K) (k : ℕ) (hdeg : R.natDegree ≤ k) :
    (R.comp (Polynomial.X + Polynomial.C c)).coeff k = R.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hsub : R.support ⊆ Finset.range (k + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg))
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul]
      have hmon : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).Monic :=
        (Polynomial.monic_X_add_C c).pow k
      have hdegk : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).natDegree = k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hc1 : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).coeff k = 1 := by
        have := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdegk] at this
      rw [hc1, mul_one]
    · intro i hi hne
      have hilt : i < k := by
        have := Finset.mem_range.mp hi; omega
      simp only [Polynomial.coeff_C_mul]
      have hdeg_lt : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ i).natDegree < k := by
        have h1 : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ i).natDegree ≤ i :=
          (Polynomial.natDegree_pow_le).trans (by
            have : (Polynomial.X + Polynomial.C c : Polynomial K).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans ?_
              simp [Polynomial.natDegree_C]
            nlinarith)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  · intro i _ hnot
    rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul, Polynomial.coeff_zero]

private lemma residue_sum_eq_zero {K : Type} [Field K] {n : ℕ}
    (a : Fin n → K) (ha : Function.Injective a) (π : Fin n → ℕ)
    (P : Polynomial K) (hP : P = 0 ∨ P.natDegree + 2 ≤ ∑ i : Fin n, π i)
    (invD : Fin n → PowerSeries K)
    (hinvD : ∀ i : Fin n,
      ((∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) : Polynomial K) :
        PowerSeries K) * invD i = 1) :
    ∑ i : Fin n,
      (if π i = 0 then (0 : K)
       else PowerSeries.coeff (π i - 1)
         (((P.comp (Polynomial.X + Polynomial.C (a i)) : Polynomial K) : PowerSeries K) * invD i)) = 0 := by
  have hP_lt : P = 0 ∨ P.natDegree < ∑ i : Fin n, π i := by
    rcases hP with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  obtain ⟨R, hR_spec, hR_eq⟩ := partial_fraction_decomp n a ha π P hP_lt
  -- Step 1: Identify each residue with `(R i).coeff (π i - 1)`
  have hres_eq : ∀ i : Fin n,
      (if π i = 0 then (0 : K)
       else PowerSeries.coeff (π i - 1)
         (((P.comp (Polynomial.X + Polynomial.C (a i)) : Polynomial K) : PowerSeries K) * invD i)) =
      (if π i = 0 then 0 else (R i).coeff (π i - 1)) := by
    intro i
    split_ifs with hπ0
    · rfl
    · have hP_comp : P.comp (Polynomial.X + Polynomial.C (a i)) =
          ∑ k : Fin n,
            (R k).comp (Polynomial.X + Polynomial.C (a i)) *
            ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) := by
        rw [hR_eq, Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.mul_comp, Polynomial.prod_comp]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        ring
      rw [hP_comp]
      have hcoe_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Polynomial K),
          ((∑ k ∈ s, g k : Polynomial K) : PowerSeries K) =
            ∑ k ∈ s, ((g k : Polynomial K) : PowerSeries K) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hcoe_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single i]
      · rw [Polynomial.coe_mul, mul_assoc, hinvD i, mul_one, Polynomial.coeff_coe]
        exact poly_comp_X_add_C_top_coeff (R i) (a i) (π i - 1)
          (Nat.le_sub_one_of_lt ((hR_spec i).2 (Nat.pos_of_ne_zero hπ0)))
      · intro k _ hki
        have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem, sub_self, map_zero, add_zero]
        -- Factor out `X ^ (π i)` in `PowerSeries K`
        let restPS : PowerSeries K :=
          (((R k).comp (Polynomial.X + Polynomial.C (a i)) *
            ∏ j ∈ (Finset.univ.erase k).erase i,
              (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) : Polynomial K) : PowerSeries K) * invD i
        have hfac : ((((R k).comp (Polynomial.X + Polynomial.C (a i)) *
            (Polynomial.X ^ (π i) *
              ∏ j ∈ (Finset.univ.erase k).erase i,
                (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j)) : Polynomial K) : PowerSeries K) * invD i) =
            (PowerSeries.X : PowerSeries K) ^ (π i) * restPS := by
          dsimp only [restPS]
          push_cast
          ring
        rw [hfac, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum_p := Finset.mem_antidiagonal.mp hp
        rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  simp_rw [hres_eq]
  -- Step 2: Compare `coeff ((∑ j, π j) - 1)` on both sides of `hR_eq`
  by_cases hsum0 : ∑ j : Fin n, π j = 0
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hi0 : π i = 0 := by
      have := Finset.single_le_sum (f := π) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [if_pos hi0]
  · let S := ∑ j : Fin n, π j
    have hLHS0 : P.coeff (S - 1) = 0 := by
      rcases hP with rfl | hle
      · exact Polynomial.coeff_zero _
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hR_eq, Polynomial.finsetSum_coeff] at hLHS0
    trans (∑ b : Fin n,
      (R b * ∏ j ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (a j)) ^ (π j)).coeff (S - 1))
    swap
    · exact hLHS0
    refine Finset.sum_congr rfl fun i _ => ?_
    let Q_i : Polynomial K := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ (π j)
    have hQi_mon : Q_i.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      (Polynomial.monic_X_sub_C (a j)).pow (π j)
    have hQi_deg : Q_i.natDegree = S - π i := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ =>
        (Polynomial.monic_X_sub_C (a j)).pow (π j)]
      have h1 : ∑ j ∈ Finset.univ.erase i, ((Polynomial.X - Polynomial.C (a j) : Polynomial K) ^ (π j)).natDegree =
          ∑ j ∈ Finset.univ.erase i, π j := Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have h2 := Finset.add_sum_erase Finset.univ π (Finset.mem_univ i)
      rw [h1]; omega
    split_ifs with hπ0
    · rw [(hR_spec i).1 hπ0, zero_mul, Polynomial.coeff_zero]
    · have hπ_pos : 0 < π i := Nat.pos_of_ne_zero hπ0
      have hπ_le : π i ≤ S := Finset.single_le_sum (f := π) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS1 : S - 1 = (π i - 1) + Q_i.natDegree := by rw [hQi_deg]; omega
      rw [hS1]
      have hRi_le : (R i).natDegree ≤ π i - 1 := Nat.le_sub_one_of_lt ((hR_spec i).2 hπ_pos)
      change (R i).coeff (π i - 1) = (R i * Q_i).coeff ((π i - 1) + Q_i.natDegree)
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single ((π i - 1, Q_i.natDegree))]
      · dsimp only
        have hlc1 : Q_i.coeff Q_i.natDegree = 1 := hQi_mon.leadingCoeff
        rw [hlc1, mul_one]
      · rintro ⟨x, y⟩ hmem hne
        have hxy : x + y = (π i - 1) + Q_i.natDegree := Finset.mem_antidiagonal.mp hmem
        by_cases hx : π i - 1 < x
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hRi_le hx), zero_mul]
        · have hy : Q_i.natDegree < y := by
            by_contra hle; push Not at hle
            exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hy, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-! ## Section 4A: Pfaffian clearing, Frobenius stretch, and twin-paired Laurent expansion -/

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (x y : Fin k × ℕ) : cauchyPairEntry z y x = - cauchyPairEntry z x y := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h : x.1 = y.1
  · rw [if_pos h.symm, if_pos h, neg_zero]
  · have h' : y.1 ≠ x.1 := Ne.symm h
    simp only [h, h', ↓reduceIte]
    by_cases hz : z x.1 = z y.1
    · rw [if_pos hz.symm, if_pos hz, neg_zero]
    · have hz' : z y.1 ≠ z x.1 := Ne.symm hz
      simp only [hz, hz', ↓reduceIte]
      have hch : Nat.choose (y.2 + x.2) y.2 = Nat.choose (x.2 + y.2) x.2 := by
        rw [add_comm y.2 x.2, Nat.choose_symm_add]
      have hsub : (z y.1 - z x.1)⁻¹ ^ (y.2 + x.2 + 1) =
          (-1 : K) ^ (x.2 + y.2 + 1) * (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1) := by
        rw [add_comm y.2 x.2, ← neg_sub (z x.1) (z y.1), inv_neg, neg_eq_neg_one_mul, mul_pow]
      rw [hch, hsub]
      have hpow : (-1 : K) ^ y.2 * (-1 : K) ^ (x.2 + y.2 + 1) = - (-1 : K) ^ x.2 := by
        rw [← pow_add]
        have heq : y.2 + (x.2 + y.2 + 1) = (x.2 + 1) + 2 * y.2 := by ring
        rw [heq, pow_add, pow_mul]
        norm_num [pow_succ]
      calc (-1 : K) ^ y.2 * (Nat.choose (x.2 + y.2) x.2 : K) *
            ((-1 : K) ^ (x.2 + y.2 + 1) * (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1))
          = ((-1 : K) ^ y.2 * (-1 : K) ^ (x.2 + y.2 + 1)) * (Nat.choose (x.2 + y.2) x.2 : K) *
            (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1) := by ring
        _ = - ((-1 : K) ^ x.2 * (Nat.choose (x.2 + y.2) x.2 : K) *
            (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1)) := by rw [hpow]; ring

private lemma pfaffianList_swap_adj {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) (a : List α) (x y : α) (d : List α) :
    pfaffianList M (a ++ y :: x :: d) = - pfaffianList M (a ++ x :: y :: d) := by
  let l1 := a ++ x :: y :: d
  let l2 := a ++ y :: x :: d
  have hlen : l2.length = l1.length := by simp [l1, l2]
  let i0 : Fin l1.length := ⟨a.length, by simp [l1]⟩
  let i1 : Fin l1.length := ⟨a.length + 1, by simp [l1]⟩
  have hi_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let σ : Equiv.Perm (Fin l1.length) := Equiv.swap i0 i1
  have hl1 : l1 = List.ofFn (fun i : Fin l1.length => l1.get i) := (List.ofFn_get l1).symm
  have hl2 : l2 = List.ofFn (fun i : Fin l1.length => l1.get (σ i)) := by
    apply List.ext_get (by simp [l1, l2]; omega)
    intro k hk1 hk2
    rw [List.get_ofFn]
    simp only [List.get_eq_getElem, Fin.cast_mk]
    by_cases hlt : k < a.length
    · have hσ : σ ⟨k, by simpa using hk2⟩ = ⟨k, by simpa using hk2⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
          simp [i0, i1] at this <;> omega
      rw [hσ]
      simp [l1, l2, List.getElem_append_left hlt]
    · by_cases heq0 : k = a.length
      · have hσ : σ ⟨k, by simpa using hk2⟩ = i1 := by
          have : (⟨k, by simpa using hk2⟩ : Fin l1.length) = i0 := Fin.ext heq0
          rw [this]; exact Equiv.swap_apply_left i0 i1
        rw [hσ]
        have hge : a.length ≤ k := by omega
        have hge1 : a.length ≤ a.length + 1 := by omega
        simp [l1, l2, i1, List.getElem_append_right hge1, heq0]
      · by_cases heq1 : k = a.length + 1
        · have hσ : σ ⟨k, by simpa using hk2⟩ = i0 := by
            have : (⟨k, by simpa using hk2⟩ : Fin l1.length) = i1 := Fin.ext heq1
            rw [this]; exact Equiv.swap_apply_right i0 i1
          rw [hσ]
          simp [l1, l2, i0, heq1]
        · have hσ : σ ⟨k, by simpa using hk2⟩ = ⟨k, by simpa using hk2⟩ := by
            apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
              simp [i0, i1] at this <;> omega
          rw [hσ]
          have hge : a.length ≤ k := by omega
          have hsub : k - a.length = (k - a.length - 2) + 2 := by omega
          simp only [l1, l2, List.getElem_append_right hge]
          have hopt : (y :: x :: d)[k - a.length]? = (x :: y :: d)[k - a.length]? := by
            rw [hsub]; rfl
          have hlt2 : k - a.length < (y :: x :: d).length := by
            have := hk1; simp only [l2, List.length_append] at this; omega
          have hlt1 : k - a.length < (x :: y :: d).length := by
            have := hk1; simp only [l2, List.length_append, List.length_cons] at this ⊢; omega
          rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt1] at hopt
          exact Option.some.inj hopt
  change pfaffianList M l2 = - pfaffianList M l1
  rw [hl2]
  conv_rhs => rw [hl1]
  have hperm := local_conc_step1.2.2.2.2.2.2 M hskew (fun i : Fin l1.length => l1.get i) σ
  change pfaffianList M (List.ofFn ((fun i : Fin l1.length => l1.get i) ∘ σ)) = _
  rw [hperm, Equiv.Perm.sign_swap hi_ne]
  simp

private lemma pfaffianList_swap_single {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) (a : List α) :
    ∀ (b : List α) (x : α) (d : List α),
      pfaffianList M (a ++ b ++ x :: d) = (-1 : R) ^ b.length * pfaffianList M (a ++ x :: b ++ d) := by
  intro b
  induction b using List.reverseRecOn with
  | nil => intro x d; simp
  | append_singleton b' y ih =>
    intro x d
    have h1 : a ++ (b' ++ [y]) ++ x :: d = (a ++ b') ++ y :: x :: d := by simp [List.append_assoc]
    have h2 : (a ++ b') ++ x :: y :: d = a ++ b' ++ x :: (y :: d) := by simp [List.append_assoc]
    have h3 : a ++ x :: b' ++ y :: d = a ++ x :: (b' ++ [y]) ++ d := by simp [List.append_assoc]
    rw [h1, pfaffianList_swap_adj M hskew (a ++ b') x y d, h2, ih x (y :: d), h3]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

private lemma pfaffianList_swap_mid {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ (c a b : List α),
      pfaffianList M (a ++ b ++ c) = (-1 : R) ^ (b.length * c.length) * pfaffianList M (a ++ c ++ b) := by
  intro c
  induction c with
  | nil => intro a b; simp
  | cons x c' ih =>
    intro a b
    rw [pfaffianList_swap_single M hskew a b x c']
    have h1 : a ++ x :: b ++ c' = (a ++ [x]) ++ b ++ c' := by simp [List.append_assoc]
    have h2 : (a ++ [x]) ++ c' ++ b = a ++ (x :: c') ++ b := by simp [List.append_assoc]
    rw [h1, ih (a ++ [x]) b, h2]
    simp only [List.length_cons, Nat.mul_succ, pow_add]
    ring

private def powExpand {K : Type} [CommRing K] (P : ℕ) (_hP : 0 < P) (f : PowerSeries K) :
    PowerSeries K :=
  PowerSeries.mk fun n => if P ∣ n then PowerSeries.coeff (n / P) f else 0

private lemma coeff_powExpand {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (powExpand P hP f) = if P ∣ n then PowerSeries.coeff (n / P) f else 0 := by
  simp [powExpand]

private lemma powExpand_add {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f g : PowerSeries K) :
    powExpand P hP (f + g) = powExpand P hP f + powExpand P hP g := by
  ext n
  simp only [map_add, coeff_powExpand]
  split_ifs <;> simp

private lemma powExpand_one {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) :
    powExpand P hP (1 : PowerSeries K) = 1 := by
  ext n
  rw [coeff_powExpand]
  cases n with
  | zero => simp
  | succ n =>
    by_cases hd : P ∣ n + 1
    · rw [if_pos hd]
      have hne : (n + 1) / P ≠ 0 := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq
        rw [hq, Nat.mul_div_cancel_left q hP]; exact hq0
      rw [PowerSeries.coeff_one, PowerSeries.coeff_one, if_neg hne, if_neg (Nat.succ_ne_zero n)]
    · rw [if_neg hd, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]

private lemma powExpand_C {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (c : K) :
    powExpand P hP (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [coeff_powExpand]
  cases n with
  | zero => simp
  | succ n =>
    by_cases hd : P ∣ n + 1
    · rw [if_pos hd]
      have hne : (n + 1) / P ≠ 0 := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq
        rw [hq, Nat.mul_div_cancel_left q hP]; exact hq0
      rw [PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg hne, if_neg (Nat.succ_ne_zero n)]
    · rw [if_neg hd, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]

private lemma powExpand_X {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) :
    powExpand P hP (PowerSeries.X : PowerSeries K) = PowerSeries.X ^ P := by
  ext n
  rw [coeff_powExpand, PowerSeries.coeff_X_pow]
  by_cases hd : P ∣ n
  · rw [if_pos hd]
    by_cases hEq : n = P
    · subst hEq
      rw [if_pos rfl, Nat.div_self hP, PowerSeries.coeff_X, if_pos rfl]
    · rw [if_neg hEq]
      have hne1 : n / P ≠ 1 := by
        intro h1; obtain ⟨q, hq⟩ := hd
        rw [hq, Nat.mul_div_cancel_left q hP] at h1
        subst h1; exact hEq (by rw [hq, mul_one])
      rw [PowerSeries.coeff_X, if_neg hne1]
  · rw [if_neg hd]
    have hEq : n ≠ P := fun h => hd (h ▸ dvd_refl P)
    rw [if_neg hEq]

private lemma powExpand_mul {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f g : PowerSeries K) :
    powExpand P hP (f * g) = powExpand P hP f * powExpand P hP g := by
  ext n
  rw [coeff_powExpand]
  conv_rhs => rw [PowerSeries.coeff_mul]
  simp_rw [coeff_powExpand]
  by_cases hd : P ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hP]
    let imgSet : Finset (ℕ × ℕ) := (Finset.antidiagonal q).image (fun p => (P * p.1, P * p.2))
    have hsub : imgSet ⊆ Finset.antidiagonal (P * q) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_antidiagonal] at hp ⊢
      dsimp only
      rw [← mul_add, hp]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [Nat.mul_div_cancel_left _ hP]
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hP heq.1) (Nat.eq_of_mul_eq_mul_left hP heq.2)
    · intro x hx hnot
      by_cases h1 : P ∣ x.1
      · by_cases h2 : P ∣ x.2
        · exfalso; apply hnot
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          rw [Finset.mem_antidiagonal] at hx
          have hab : a + b = q := by
            have : P * (a + b) = P * q := by linarith
            exact Nat.eq_of_mul_eq_mul_left hP this
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_antidiagonal.mpr hab, Prod.ext ha.symm hb.symm⟩
        · simp [h2]
      · simp [h1]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : P ∣ x.1
    · have h2 : ¬ P ∣ x.2 := by
        intro h2
        rw [Finset.mem_antidiagonal] at hx
        exact hd (hx ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma powExpand_prod {K : Type} [CommRing K] {ι : Type*} (P : ℕ) (hP : 0 < P)
    (s : Finset ι) (f : ι → PowerSeries K) :
    powExpand P hP (∏ i ∈ s, f i) = ∏ i ∈ s, powExpand P hP (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [powExpand_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, powExpand_mul, ih]

private lemma powExpand_X_pow {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (k : ℕ) :
    powExpand P hP ((PowerSeries.X : PowerSeries K) ^ k) = PowerSeries.X ^ (P * k) := by
  induction k with
  | zero => simp [powExpand_one]
  | succ k ih =>
    rw [pow_succ, powExpand_mul, ih, powExpand_X, ← pow_add, Nat.mul_succ]

private lemma powExpand_poly {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (q : Polynomial K) :
    powExpand P hP (q : PowerSeries K) = ((q.comp (Polynomial.X ^ P) : Polynomial K) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.coe_add, powExpand_add, ih₁, ih₂, Polynomial.add_comp, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← pow_mul]
    push_cast
    rw [powExpand_mul, powExpand_C, powExpand_X_pow]

private lemma poly_comp_add_pow_charP (p : ℕ) [Fact (Nat.Prime p)]
    {K : Type} [Field K] [Algebra (ZMod p) K] (e_P : ℕ) (c : K) :
    (Polynomial.X + Polynomial.C c : Polynomial K) ^ (p ^ e_P) =
      Polynomial.X ^ (p ^ e_P) + Polynomial.C (c ^ (p ^ e_P)) := by
  have : CharP K p := charP_of_algebra_zmod p K
  have h := map_add (frobPowHom (Polynomial K) p e_P) Polynomial.X (Polynomial.C c)
  simp only [frobPowHom_apply] at h
  rw [h, map_pow]

private lemma powExpand_comp_shift_charP (p : ℕ) [Fact (Nat.Prime p)]
    {K : Type} [Field K] [Algebra (ZMod p) K] (e_P : ℕ) (q : Polynomial K) (c : K) :
    (((q.comp (Polynomial.X ^ (p ^ e_P))).comp (Polynomial.X + Polynomial.C c) : Polynomial K) :
      PowerSeries K) =
    powExpand (p ^ e_P) (pow_pos (Fact.out : Nat.Prime p).pos e_P)
      ((q.comp (Polynomial.X + Polynomial.C (c ^ (p ^ e_P))) : Polynomial K) : PowerSeries K) := by
  have hP : 0 < p ^ e_P := pow_pos (Fact.out : Nat.Prime p).pos e_P
  rw [powExpand_poly (p ^ e_P) hP]
  congr 1
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
  congr 1
  rw [Polynomial.pow_comp, Polynomial.X_comp, poly_comp_add_pow_charP p e_P c,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]

private def shiftRat {K : Type} [Field K] (c : K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := Polynomial K) (K := RatFunc K)
    (g := (algebraMap (Polynomial K) (RatFunc K)).comp
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)))
    (by
      intro q₁ q₂ hq
      have h1 : q₁.comp (Polynomial.X + Polynomial.C c) = q₂.comp (Polynomial.X + Polynomial.C c) :=
        (IsFractionRing.injective (Polynomial K) (RatFunc K)) hq
      have h2 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C c)) h1
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X] at h2
      exact h2)

private lemma shiftRat_algebraMap {K : Type} [Field K] (c : K) (q : Polynomial K) :
    shiftRat c (algebraMap (Polynomial K) (RatFunc K) q) =
      algebraMap (Polynomial K) (RatFunc K) (q.comp (Polynomial.X + Polynomial.C c)) := by
  unfold shiftRat
  exact IsFractionRing.lift_algebraMap _ q

private lemma shiftRat_C {K : Type} [Field K] (c a : K) :
    shiftRat c (RatFunc.C a) = RatFunc.C a := by
  have hC : RatFunc.C a = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a) := rfl
  rw [hC, shiftRat_algebraMap, Polynomial.C_comp]

private lemma shiftRat_X {K : Type} [Field K] (c : K) :
    shiftRat c (RatFunc.X : RatFunc K) = RatFunc.X + RatFunc.C c := by
  have hX : (RatFunc.X : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) Polynomial.X := rfl
  have hC : RatFunc.C c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := rfl
  rw [hX, shiftRat_algebraMap, Polynomial.X_comp, map_add, ← hX, ← hC]

private def energyAt {m : ℕ} (l : List (Fin (m + 1) × ℕ)) (x : Fin (m + 1)) : ℕ :=
  ((l.filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1)).sum

private def capOf {m : ℕ} (l : List (Fin (m + 1) × ℕ)) (u : Fin m) : ℕ :=
  (energyAt l (Fin.castSucc u) + energyAt l (Fin.last m)) / 2

private lemma energyAt_cons {m : ℕ} (a : Fin (m + 1) × ℕ) (rest : List (Fin (m + 1) × ℕ))
    (x : Fin (m + 1)) :
    energyAt (a :: rest) x = (if a.1 = x then 2 * a.2 + 1 else 0) + energyAt rest x := by
  unfold energyAt
  by_cases h : a.1 = x
  · simp [h]
  · simp [h]

private lemma energyAt_eraseIdx {m : ℕ} :
    ∀ (l : List (Fin (m + 1) × ℕ)) (k : Fin l.length) (x : Fin (m + 1)),
      energyAt l x = (if (l.get k).1 = x then 2 * (l.get k).2 + 1 else 0) +
        energyAt (l.eraseIdx k.1) x := by
  intro l
  induction l with
  | nil => intro k; exact Fin.elim0 k
  | cons a rest ih =>
    intro k x
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.eraseIdx_zero, List.tail_cons, List.get_eq_getElem,
        List.getElem_cons_zero]
      exact energyAt_cons a rest x
    | succ k' =>
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
      rw [energyAt_cons, energyAt_cons, ih k' x]
      simp only [List.get_eq_getElem]
      ring

private lemma pfaffClearPoly {K : Type} [Field K] {m : ℕ} (t : Fin m → K)
    (ht : Function.Injective t) :
    ∀ (n : ℕ) (l : List (Fin (m + 1) × ℕ)), l.length = n →
      ∃ P : Polynomial K,
        (P = 0 ∨ P.natDegree ≤ ∑ u : Fin m, capOf l u) ∧
        (algebraMap (Polynomial K) (RatFunc K) P =
          (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
            ((Polynomial.X - Polynomial.C (t u)) ^ (capOf l u))) *
          pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) l) ∧
        (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
          P.eval s₀ =
            (∏ u : Fin m, (s₀ - t u) ^ (capOf l u)) *
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen
    rcases l with _ | ⟨x, rest⟩
    · refine ⟨1, Or.inr (by simp), ?_, fun _ _ => by simp [capOf, energyAt, pfaffianList]⟩
      simp [capOf, energyAt, pfaffianList]
    · rcases rest with _ | ⟨y, rest'⟩
      · refine ⟨0, Or.inl rfl, ?_, fun _ _ => by simp [pfaffianList]⟩
        simp [pfaffianList]
      · let tail := y :: rest'
        have hrec : ∀ k : Fin tail.length,
            ∃ P_k : Polynomial K,
              (P_k = 0 ∨ P_k.natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u) ∧
              (algebraMap (Polynomial K) (RatFunc K) P_k =
                (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                  ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) *
                ((-1 : RatFunc K) ^ k.1 *
                  cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x (tail.get k) *
                  pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X))
                    (tail.eraseIdx k.1))) ∧
              (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
                P_k.eval s₀ =
                  (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) *
                  ((-1 : K) ^ k.1 *
                    cauchyPairEntry (Fin.snoc t s₀) x (tail.get k) *
                    pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) (tail.eraseIdx k.1))) := by
          intro k
          let z := tail.get k
          let rem := tail.eraseIdx k.1
          have hrem_lt : rem.length < n := by
            have h1 : rem.length = tail.length - 1 := List.length_eraseIdx_of_lt k.2
            have h2 : tail.length + 1 = n := by simpa [tail] using hlen
            omega
          obtain ⟨P_rem, hdeg_rem, hrat_rem, hev_rem⟩ := ih rem.length hrem_lt rem rfl
          have hen_split : ∀ v : Fin (m + 1),
              energyAt (x :: tail) v =
                (if x.1 = v then 2 * x.2 + 1 else 0) +
                (if z.1 = v then 2 * z.2 + 1 else 0) +
                energyAt rem v := fun v => by
            rw [energyAt_cons, energyAt_eraseIdx tail k v]; ring
          have hcap_le : ∀ u : Fin m, capOf rem u ≤ capOf (x :: tail) u := fun u => by
            unfold capOf
            have h1 := hen_split (Fin.castSucc u)
            have h2 := hen_split (Fin.last m)
            omega
          -- Case split on `x.1` and `z.1` via `Fin.lastCases`
          by_cases hx_last : x.1 = Fin.last m
          · by_cases hz_last : z.1 = Fin.last m
            · -- Both at `Fin.last m`: entry is `0`
              refine ⟨0, Or.inl rfl, ?_, fun s₀ _ => ?_⟩
              · have h0 : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z = 0 := by
                  simp [cauchyPairEntry, hx_last, hz_last]
                change algebraMap (Polynomial K) (RatFunc K) 0 =
                  _ * (_ * cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z * _)
                rw [map_zero, h0, mul_zero, zero_mul, mul_zero]
              · have h0 : cauchyPairEntry (Fin.snoc t s₀) x z = 0 := by
                  simp [cauchyPairEntry, hx_last, hz_last]
                change (0 : Polynomial K).eval s₀ = _ * (_ * cauchyPairEntry (Fin.snoc t s₀) x z * _)
                rw [Polynomial.eval_zero, h0, mul_zero, zero_mul, mul_zero]
            · -- `x.1 = Fin.last m`, `z.1 = Fin.castSucc u₀`
              let u₀ : Fin m := ⟨z.1.1, by
                have := z.1.2
                have hne : z.1.1 ≠ m := fun h => hz_last (Fin.ext h)
                omega⟩
              have hz_eq : z.1 = Fin.castSucc u₀ := Fin.ext rfl
              have hcap_u0 : capOf (x :: tail) u₀ = capOf rem u₀ + (x.2 + z.2 + 1) := by
                unfold capOf
                have h1 := hen_split (Fin.castSucc u₀)
                have h2 := hen_split (Fin.last m)
                have hne_u0 : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                simp only [hx_last, hz_eq, ↓reduceIte, hne_u0, hne_u0.symm] at h1 h2
                omega
              let c_xz : K := (-1 : K) ^ k.1 * ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K))
              let fac_poly : Polynomial K :=
                ∏ u ∈ Finset.univ.erase u₀,
                  (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree =
                  ∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_diff :
                      (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u : Fin m, capOf rem u ≤ ∑ u : Fin m, capOf (x :: tail) u := by
                    have hsplit1 := Finset.add_sum_erase Finset.univ (capOf rem) (Finset.mem_univ u₀)
                    have hsplit2 := Finset.add_sum_erase Finset.univ (capOf (x :: tail)) (Finset.mem_univ u₀)
                    have hsum_er : (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u ∈ Finset.univ.erase u₀, capOf rem u =
                        ∑ u ∈ Finset.univ.erase u₀, capOf (x :: tail) u := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                    omega
                  omega
              · -- RatFunc identity
                have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_lu : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                  have hXne : (RatFunc.X : RatFunc K) ≠ RatFunc.C (t u₀) := by
                    intro heq
                    have h1 := (IsFractionRing.injective (Polynomial K) (RatFunc K)) heq
                    have := congrArg Polynomial.natDegree h1
                    simp at this
                  simp only [hx_last, hz_eq, hne_lu, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hXne]
                  have hsub : (RatFunc.X - RatFunc.C (t u₀) : RatFunc K) =
                      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)) := by
                    rw [map_sub]; rfl
                  rw [hsub]
                  simp [map_mul, map_pow, map_neg, map_one, map_natCast]
                have hXsub_ne : (algebraMap (Polynomial K) (RatFunc K)
                    (Polynomial.X - Polynomial.C (t u₀))) ≠ 0 := by
                  intro h0
                  have := (IsFractionRing.injective (Polynomial K) (RatFunc K)) (h0.trans (map_zero _).symm)
                  exact (Polynomial.monic_X_sub_C (t u₀)).ne_zero this
                have hprod_split :
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) =
                    algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase (Finset.univ)
                        (fun u => algebraMap (Polynomial K) (RatFunc K)
                          ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) (Finset.mem_univ u₀),
                      hcap_u0, pow_add, map_mul]
                  have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                      (∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) =
                      ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u)) := by
                    dsimp only [fac_poly]
                    rw [map_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ capOf rem u₀) *
                          algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) fac_poly *
                            ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) := by rw [hfac_map]
                    _ = _ := by ring
                have hcancel : algebraMap (Polynomial K) (RatFunc K)
                    ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) = 1 := by
                  rw [map_pow, ← mul_pow, mul_inv_cancel₀ hXsub_ne, one_pow]
                dsimp only [P_k, z, rem] at hM_rat hprod_split hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat, hprod_split]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one, map_natCast]
                rw [hc_map]
                calc _ = (algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^ (x.2 + z.2 + 1)) *
                        ((-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                          algebraMap (Polynomial K) (RatFunc K) fac_poly *
                          ((∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) *
                            pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) rem)) := by
                      rw [hcancel, one_mul]
                  _ = _ := by ring
              · -- Pointwise evaluation at `s₀`
                intro s₀ hs₀
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_lu : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                  have hsne : s₀ ≠ t u₀ := (hs₀ u₀).symm
                  simp only [hx_last, hz_eq, hne_lu, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hsne]
                have hsne_sub : s₀ - t u₀ ≠ 0 := sub_ne_zero.mpr (hs₀ u₀).symm
                have hprod_ev : (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) =
                    fac_poly.eval s₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                    (∏ u : Fin m, (s₀ - t u) ^ (capOf rem u)) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ (fun u => (s₀ - t u) ^ capOf rem u) (Finset.mem_univ u₀),
                      hcap_u0, pow_add]
                  have hfac_ev : fac_poly.eval s₀ *
                      (∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) =
                      ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf (x :: tail) u := by
                    dsimp only [fac_poly]
                    rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                    rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = (s₀ - t u₀) ^ capOf rem u₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                          (fac_poly.eval s₀ * ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) := by
                        rw [hfac_ev]
                    _ = _ := by ring
                have hcancel_ev : (s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) = 1 := by
                  rw [← mul_pow, mul_inv_cancel₀ hsne_sub, one_pow]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hprod_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, hprod_ev]
                calc _ = ((s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1)) *
                        (((-1 : K) ^ k.1 * ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K))) *
                          fac_poly.eval s₀ *
                          ((∏ u : Fin m, (s₀ - t u) ^ capOf rem u) *
                            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) rem)) := by
                      rw [hcancel_ev, one_mul]
                  _ = _ := by ring
          · -- `x.1 = Fin.castSucc u₀`
            let u₀ : Fin m := ⟨x.1.1, by
              have := x.1.2
              have hne : x.1.1 ≠ m := fun h => hx_last (Fin.ext h)
              omega⟩
            have hx_eq : x.1 = Fin.castSucc u₀ := Fin.ext rfl
            by_cases hz_last : z.1 = Fin.last m
            · -- `x.1 = Fin.castSucc u₀`, `z.1 = Fin.last m`
              have hcap_u0 : capOf (x :: tail) u₀ = capOf rem u₀ + (x.2 + z.2 + 1) := by
                unfold capOf
                have h1 := hen_split (Fin.castSucc u₀)
                have h2 := hen_split (Fin.last m)
                have hne_u0 : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                simp only [hx_eq, hz_last, ↓reduceIte, hne_u0, hne_u0.symm] at h1 h2
                omega
              let c_xz : K := (-1 : K) ^ k.1 * ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K))
              let fac_poly : Polynomial K :=
                ∏ u ∈ Finset.univ.erase u₀,
                  (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree =
                  ∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_diff :
                      (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u : Fin m, capOf rem u ≤ ∑ u : Fin m, capOf (x :: tail) u := by
                    have hsplit1 := Finset.add_sum_erase Finset.univ (capOf rem) (Finset.mem_univ u₀)
                    have hsplit2 := Finset.add_sum_erase Finset.univ (capOf (x :: tail)) (Finset.mem_univ u₀)
                    have hsum_er : (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u ∈ Finset.univ.erase u₀, capOf rem u =
                        ∑ u ∈ Finset.univ.erase u₀, capOf (x :: tail) u := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                    omega
                  omega
              · have hsign_neg : (-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1) = (-1 : K) ^ (z.2 + 1) := by
                  rw [← pow_add]
                  have heq : x.2 + (x.2 + z.2 + 1) = (z.2 + 1) + 2 * x.2 := by ring
                  rw [heq, pow_add, pow_mul]; norm_num
                have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_ul : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                  have hXne : RatFunc.C (t u₀) ≠ (RatFunc.X : RatFunc K) := by
                    intro heq
                    have h1 := (IsFractionRing.injective (Polynomial K) (RatFunc K)) heq
                    have := congrArg Polynomial.natDegree h1
                    simp at this
                  simp only [hx_eq, hz_last, hne_ul, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hXne]
                  have hsub : (RatFunc.C (t u₀) - RatFunc.X : RatFunc K)⁻¹ ^ (x.2 + z.2 + 1) =
                      (-1 : RatFunc K) ^ (x.2 + z.2 + 1) *
                      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                        (x.2 + z.2 + 1) := by
                    rw [← neg_sub RatFunc.X (RatFunc.C (t u₀)), inv_neg, neg_eq_neg_one_mul, mul_pow]
                    have hsub2 : (RatFunc.X - RatFunc.C (t u₀) : RatFunc K) =
                        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)) := by
                      rw [map_sub]; rfl
                    rw [hsub2]
                  rw [hsub]
                  have hsign_r : (-1 : RatFunc K) ^ x.2 * (-1 : RatFunc K) ^ (x.2 + z.2 + 1) =
                      (-1 : RatFunc K) ^ (z.2 + 1) := by
                    have := congrArg (RatFunc.C : K →+* RatFunc K) hsign_neg
                    simpa [map_mul, map_pow, map_neg, map_one] using this
                  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
                  calc _ = ((-1 : RatFunc K) ^ x.2 * (-1 : RatFunc K) ^ (x.2 + z.2 + 1)) *
                          (Nat.choose (x.2 + z.2) x.2 : RatFunc K) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                            (x.2 + z.2 + 1) := by ring
                    _ = _ := by rw [hsign_r]
                have hXsub_ne : (algebraMap (Polynomial K) (RatFunc K)
                    (Polynomial.X - Polynomial.C (t u₀))) ≠ 0 := by
                  intro h0
                  have := (IsFractionRing.injective (Polynomial K) (RatFunc K)) (h0.trans (map_zero _).symm)
                  exact (Polynomial.monic_X_sub_C (t u₀)).ne_zero this
                have hprod_split :
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) =
                    algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ
                        (fun u => algebraMap (Polynomial K) (RatFunc K)
                          ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) (Finset.mem_univ u₀),
                      hcap_u0, pow_add, map_mul]
                  have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                      (∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) =
                      ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u)) := by
                    dsimp only [fac_poly]
                    rw [map_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ capOf rem u₀) *
                          algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) fac_poly *
                            ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) := by rw [hfac_map]
                    _ = _ := by ring
                have hcancel : algebraMap (Polynomial K) (RatFunc K)
                    ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) = 1 := by
                  rw [map_pow, ← mul_pow, mul_inv_cancel₀ hXsub_ne, one_pow]
                dsimp only [P_k, z, rem] at hM_rat hprod_split hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat, hprod_split]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one, map_natCast]
                rw [hc_map]
                calc _ = (algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^ (x.2 + z.2 + 1)) *
                        ((-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                          algebraMap (Polynomial K) (RatFunc K) fac_poly *
                          ((∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) *
                            pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) rem)) := by
                      rw [hcancel, one_mul]
                  _ = _ := by ring
              · intro s₀ hs₀
                have hsign_neg : (-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1) = (-1 : K) ^ (z.2 + 1) := by
                  rw [← pow_add]
                  have heq : x.2 + (x.2 + z.2 + 1) = (z.2 + 1) + 2 * x.2 := by ring
                  rw [heq, pow_add, pow_mul]; norm_num
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_ul : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                  have hsne : t u₀ ≠ s₀ := hs₀ u₀
                  simp only [hx_eq, hz_last, hne_ul, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hsne]
                  rw [← neg_sub s₀ (t u₀), inv_neg, neg_eq_neg_one_mul (s₀ - t u₀)⁻¹, mul_pow]
                  calc (-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K) *
                        ((-1 : K) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1))
                      = ((-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1)) * (Nat.choose (x.2 + z.2) x.2 : K) *
                        (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by ring
                    _ = (-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K) *
                        (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by rw [hsign_neg]
                have hsne_sub : s₀ - t u₀ ≠ 0 := sub_ne_zero.mpr (hs₀ u₀).symm
                have hprod_ev : (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) =
                    fac_poly.eval s₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                    (∏ u : Fin m, (s₀ - t u) ^ (capOf rem u)) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ (fun u => (s₀ - t u) ^ capOf rem u) (Finset.mem_univ u₀),
                      hcap_u0, pow_add]
                  have hfac_ev : fac_poly.eval s₀ *
                      (∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) =
                      ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf (x :: tail) u := by
                    dsimp only [fac_poly]
                    rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                    rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = (s₀ - t u₀) ^ capOf rem u₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                          (fac_poly.eval s₀ * ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) := by
                        rw [hfac_ev]
                    _ = _ := by ring
                have hcancel_ev : (s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) = 1 := by
                  rw [← mul_pow, mul_inv_cancel₀ hsne_sub, one_pow]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hprod_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, hprod_ev]
                calc _ = ((s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1)) *
                        (((-1 : K) ^ k.1 * ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K))) *
                          fac_poly.eval s₀ *
                          ((∏ u : Fin m, (s₀ - t u) ^ capOf rem u) *
                            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) rem)) := by
                      rw [hcancel_ev, one_mul]
                  _ = _ := by ring
            · -- Both `x.1 = Fin.castSucc u₀` and `z.1 = Fin.castSucc v₀`: constant entry!
              let v₀ : Fin m := ⟨z.1.1, by
                have := z.1.2
                have hne : z.1.1 ≠ m := fun h => hz_last (Fin.ext h)
                omega⟩
              have hz_eq : z.1 = Fin.castSucc v₀ := Fin.ext rfl
              let c_xz : K := (-1 : K) ^ k.1 * cauchyPairEntry t (u₀, x.2) (v₀, z.2)
              let fac_poly : Polynomial K :=
                ∏ u : Fin m, (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree = ∑ u : Fin m, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_eq : (∑ u : Fin m, (capOf (x :: tail) u - capOf rem u)) +
                      ∑ u : Fin m, capOf rem u = ∑ u : Fin m, capOf (x :: tail) u := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                  omega
              · have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C (cauchyPairEntry t (u₀, x.2) (v₀, z.2)) := by
                  unfold cauchyPairEntry cauchyKernel
                  by_cases huv : u₀ = v₀
                  · rw [hx_eq, hz_eq, huv]; simp
                  · have hne_cs : Fin.castSucc u₀ ≠ Fin.castSucc v₀ := fun h => huv (Fin.castSucc_injective m h)
                    have htne : t u₀ ≠ t v₀ := fun h => huv (ht h)
                    have htne_r : RatFunc.C (t u₀) ≠ RatFunc.C (t v₀) := fun h => htne (RatFunc.C.injective h)
                    simp only [hx_eq, hz_eq, hne_cs, huv, ↓reduceIte, Fin.snoc_castSucc, htne, htne_r]
                    simp [map_mul, map_pow, map_neg, map_one, map_natCast, map_inv₀, map_sub]
                have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) =
                    ∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ capOf (x :: tail) u) := by
                  dsimp only [fac_poly]
                  rw [map_prod, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun u _ => ?_
                  rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                dsimp only [P_k, z, rem] at hM_rat hfac_map hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C (cauchyPairEntry t (u₀, x.2) (v₀, z.2)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one]
                rw [hc_map, ← hfac_map]; ring
              · intro s₀ hs₀
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    cauchyPairEntry t (u₀, x.2) (v₀, z.2) := by
                  unfold cauchyPairEntry cauchyKernel
                  by_cases huv : u₀ = v₀
                  · rw [hx_eq, hz_eq, huv]; simp
                  · have hne_cs : Fin.castSucc u₀ ≠ Fin.castSucc v₀ := fun h => huv (Fin.castSucc_injective m h)
                    simp [hx_eq, hz_eq, hne_cs, huv]
                have hfac_ev : fac_poly.eval s₀ * (∏ u : Fin m, (s₀ - t u) ^ capOf rem u) =
                    ∏ u : Fin m, (s₀ - t u) ^ capOf (x :: tail) u := by
                  dsimp only [fac_poly]
                  rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun u _ => ?_
                  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                  rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hfac_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, ← hfac_ev]
                ring
        choose P_k hPk_deg hPk_rat hPk_ev using hrec
        refine ⟨∑ k : Fin tail.length, P_k k, ?_, ?_, ?_⟩
        · by_cases hsum0 : (∑ k : Fin tail.length, P_k k) = 0
          · exact Or.inl hsum0
          · right
            have hle : ∀ k : Fin tail.length, (P_k k).natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u := fun k => by
              rcases hPk_deg k with h0 | hle
              · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
              · exact hle
            have hlt : (∑ k : Fin tail.length, P_k k).natDegree < (∑ u : Fin m, capOf (x :: tail) u) + 1 :=
              natDegree_sum_lt_of_forall_lt _ _ _ (Nat.succ_pos _) fun k _ => Nat.lt_succ_of_le (hle k)
            change (∑ k : Fin tail.length, P_k k).natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u
            omega
        · rw [map_sum]
          conv_rhs => unfold pfaffianList
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => hPk_rat k
        · intro s₀ hs₀
          rw [Polynomial.eval_finsetSum]
          conv_rhs => unfold pfaffianList
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => hPk_ev k s₀ hs₀

private lemma energyAt_cauchyVerts_snoc {m : ℕ} {e : Fin m → ℕ} {g : ℕ}
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x)
    (∀ u : Fin m, energyAt allVerts (Fin.castSucc u) = e u) ∧
    energyAt allVerts (Fin.last m) = g := by
  intro m_snoc allVerts
  have hgen : ∀ x : Fin (m + 1),
      energyAt allVerts x = m_snoc x := by
    intro x
    unfold energyAt allVerts cauchyVerts
    have hflat : ∀ (l : List (Fin (m + 1))) (F : Fin (m + 1) → List (Fin (m + 1) × ℕ)),
        ((l.flatMap F).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1) =
        l.flatMap (fun j => ((F j).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1)) := by
      intro l F
      induction l with
      | nil => rfl
      | cons a rest ih => simp [List.filter_append, List.map_append, ih]
    rw [hflat]
    have hsum_flat : ∀ (l : List (Fin (m + 1))) (G : Fin (m + 1) → List ℕ),
        (l.flatMap G).sum = (l.map (fun j => (G j).sum)).sum := by
      intro l G
      induction l with
      | nil => rfl
      | cons a rest ih => simp [List.sum_append, ih]
    rw [hsum_flat, list_sum_eq_fin_sum]
    let gTerm : Fin (m + 1) → ℕ := fun j =>
      ((((Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
        ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) j).1.sort (· ≤ ·)).map
        (fun a => (j, a))).filter (fun p => decide (p.1 = x)) |>.map (fun p => 2 * p.2 + 1)).sum
    have hlen : ((List.finRange (m + 1)).map gTerm).length = m + 1 := by simp
    change (∑ i : Fin ((List.finRange (m + 1)).map gTerm).length, ((List.finRange (m + 1)).map gTerm).get i) = _
    rw [Fintype.sum_equiv (finCongr hlen) _ gTerm (fun i => by simp [List.get_eq_getElem]; rfl)]
    rw [Finset.sum_eq_single x]
    · dsimp only [gTerm]
      have hfilt : ∀ (l : List ℕ),
          ((l.map (fun a => (x, a))).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1) =
          l.map (fun a => 2 * a + 1) := by
        intro l; induction l with | nil => rfl | cons a r ih => simp [ih]
      rw [hfilt, ← finset_sum_eq_sort_sum]
      exact (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
        ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x).2
    · intro j _ hne
      dsimp only [gTerm]
      have hfilt0 : ∀ (l : List ℕ),
          (l.map (fun a => (j, a))).filter (fun p => decide (p.1 = x)) = [] := by
        intro l; induction l with | nil => rfl | cons a r ih => simp [hne, ih]
      rw [hfilt0]; rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact ⟨fun u => by simpa [m_snoc] using hgen (Fin.castSucc u), by simpa [m_snoc] using hgen (Fin.last m)⟩

private lemma finRange_split_le_gt (m : ℕ) (u : Fin m) :
    (List.finRange m =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) ++
      (List.finRange m).filter (fun v => decide (u.1 < v.1))) ∧
    (List.finRange (m + 1) =
      ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ) ∧
    ((List.finRange m).filter (fun v => decide (u.1 < v.1)) =
      (Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·)) := by
  have hsplit_k : ∀ (k n : ℕ), List.finRange n =
      (List.finRange n).filter (fun v => decide (v.1 < k)) ++
      (List.finRange n).filter (fun v => decide (k ≤ v.1)) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ_last, List.filter_append, List.filter_append]
      by_cases hnk : n < k
      · have h1 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (v.1 < k)) =
            (List.finRange n).map Fin.castSucc :=
          List.filter_eq_self.mpr fun v hv => by
            obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
            simp; omega
        have h2 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (k ≤ v.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun v hv => by
            obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
            simp; omega
        simp [h1, h2, hnk, show ¬ k ≤ n by omega]
      · have hkn : k ≤ n := by omega
        have h1 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (v.1 < k)) =
            ((List.finRange n).filter (fun v => decide (v.1 < k))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        have h2 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (k ≤ v.1)) =
            ((List.finRange n).filter (fun v => decide (k ≤ v.1))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        simp only [h1, h2, List.filter_cons, Fin.val_last, decide_eq_true_eq, hkn, ↓reduceIte,
          show ¬ n < k by omega, decide_false, Bool.false_eq_true, List.filter_nil, List.append_nil]
        rw [← List.append_assoc, ← List.map_append, ← ih]
  have hs := hsplit_k (u.1 + 1) m
  have hA_eq : (List.finRange m).filter (fun v => decide (v.1 < u.1 + 1)) =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) := by
    congr 1; funext v; simp
  have hB_eq : (List.finRange m).filter (fun v => decide (u.1 + 1 ≤ v.1)) =
      (List.finRange m).filter (fun v => decide (u.1 < v.1)) := rfl
  have h1 : List.finRange m =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) ++
      (List.finRange m).filter (fun v => decide (u.1 < v.1)) := by
    rwa [hA_eq, hB_eq] at hs
  have h2 : List.finRange (m + 1) =
      ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ := by
    -- Both lists are strictly increasing (`Pairwise (· < ·)`) and have the same elements!
    let L := ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ
    have hpw_fr : (List.finRange (m + 1)).Pairwise (· < ·) :=
      List.pairwise_iff_get.mpr fun a b hab => by simpa using hab
    have hpw_m : (List.finRange m).Pairwise (· < ·) :=
      List.pairwise_iff_get.mpr fun a b hab => by simpa using hab
    have hpw_L : L.Pairwise (· < ·) := by
      dsimp only [L]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨(hpw_m.filter _).map Fin.castSucc (fun _ _ h => h), List.pairwise_singleton _ _,
          fun x hx y hy => ?_⟩,
        (hpw_m.filter _).map Fin.succ (fun _ _ h => Nat.succ_lt_succ h), fun x hx y hy => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy; subst hy
        simp only [List.mem_filter, decide_eq_true_eq] at hv
        exact Fin.lt_def.mpr (by simp; omega)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        simp only [List.mem_filter, decide_eq_true_eq] at hv
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx1
          simp only [List.mem_filter, decide_eq_true_eq] at hw
          exact Fin.lt_def.mpr (by simp; omega)
        · simp only [List.mem_singleton] at hx2; subst hx2
          exact Fin.lt_def.mpr (by simp; omega)
    have hnd_L : L.Nodup := hpw_L.imp fun h => ne_of_lt h
    have hperm : (List.finRange (m + 1)).Perm L := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_finRange (m + 1)) hnd_L]
      intro x
      simp only [List.mem_finRange, true_iff, L, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq, List.mem_singleton]
      by_cases hlt : x.1 ≤ u.1
      · left; left; exact ⟨⟨x.1, by omega⟩, ⟨trivial, hlt⟩, Fin.ext rfl⟩
      · by_cases heq : x.1 = u.1 + 1
        · left; right; exact Fin.ext heq
        · right; have hx2 := x.2
          refine ⟨⟨x.1 - 1, by omega⟩, ⟨trivial, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hpw_fr.imp fun h => le_of_lt h) (hpw_L.imp fun h => le_of_lt h)
  have h3 : (List.finRange m).filter (fun v => decide (u.1 < v.1)) =
      (Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·) := by
    have hperm : ((List.finRange m).filter (fun v => decide (u.1 < v.1))).Perm
        ((Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (Finset.sort_nodup _ _)]
      intro v; simp
    have hpw1 : ((List.finRange m).filter (fun v => decide (u.1 < v.1))).Pairwise (· ≤ ·) :=
      (List.pairwise_iff_get.mpr fun a b hab => le_of_lt (by simpa using hab)).filter _
    have hpw2 := Finset.pairwise_sort (Finset.univ.filter (fun v : Fin m => u.1 < v.1)) (· ≤ ·)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
  exact ⟨h1, h2, h3⟩

private lemma single_species_block_swap {K : Type} [Field K] {m : ℕ}
    (t : Fin m → K) (e : Fin m → ℕ) (g : ℕ)
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) (u : Fin m) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x)
    let blk : Fin (m + 1) → Fin m := fun i =>
      if h1 : i.1 ≤ u.1 then ⟨i.1, by omega⟩
      else if _h2 : i.1 = u.1 + 1 then u
      else ⟨i.1 - 1, by omega⟩
    let i1 : Fin (m + 1) := ⟨u.1 + 1, by omega⟩
    let α : Fin (m + 1) → K := fun i => if i = i1 then 1 else 0
    let h_blk : Fin (m + 1) → ℕ := fun i => if i = i1 then g else e (blk i)
    let I_blk : ∀ i : Fin (m + 1), StrictPart (h_blk i) := fun i =>
      if h : i = i1 then ⟨w.1, by simp [h_blk, h, w.2]⟩
      else ⟨(I (blk i)).1, by simp [h_blk, h, (I (blk i)).2]⟩
    pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts =
      RatFunc.C ((-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card)) *
      pfaffianList (cauchyPairEntry (fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i)))
        (cauchyVerts I_blk) := by
  intro m_snoc allVerts blk i1 α h_blk I_blk
  let pts_blk : Fin (m + 1) → RatFunc K := fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i)
  let pts_orig : Fin (m + 1) → RatFunc K := Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u))
  let permIdx : Fin (m + 1) → Fin (m + 1) := fun i =>
    if h : i.1 ≤ u.1 then ⟨i.1, i.2⟩
    else if h2 : i = i1 then Fin.last m
    else ⟨i.1 - 1, by omega⟩
  have hpts_eq : ∀ i : Fin (m + 1), pts_orig (permIdx i) = pts_blk i := fun i => by
    dsimp only [pts_orig, pts_blk, permIdx, blk, α]
    by_cases h1 : i.1 ≤ u.1
    · have hne1 : i ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      rw [dif_pos h1, dif_pos h1, if_neg hne1]
      have hcs : (⟨i.1, i.2⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
      rw [hcs, Fin.snoc_castSucc]; simp
    · by_cases h2 : i = i1
      · subst h2
        rw [dif_neg h1, dif_pos rfl, dif_neg h1, dif_pos rfl, if_pos rfl, Fin.snoc_last]
        simp [add_comm]
      · have h2v : i.1 ≠ u.1 + 1 := fun h => h2 (Fin.ext h)
        rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2v, if_neg h2]
        have hcs : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1 - 1, by omega⟩ := rfl
        rw [hcs, Fin.snoc_castSucc]; simp
  have hpinj : Function.Injective permIdx := by
    intro a b hab
    have habv : (permIdx a).1 = (permIdx b).1 := congrArg Fin.val hab
    dsimp only [permIdx] at habv
    by_cases ha1 : a.1 ≤ u.1 <;> by_cases hb1 : b.1 ≤ u.1
    · rw [dif_pos ha1, dif_pos hb1] at habv; exact Fin.ext habv
    · by_cases hb2 : b = i1
      · rw [dif_pos ha1, dif_neg hb1, dif_pos hb2] at habv; simp at habv; omega
      · rw [dif_pos ha1, dif_neg hb1, dif_neg hb2] at habv
        have : b.1 ≠ u.1 + 1 := fun h => hb2 (Fin.ext h)
        dsimp at habv; omega
    · by_cases ha2 : a = i1
      · rw [dif_neg ha1, dif_pos ha2, dif_pos hb1] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_pos hb1] at habv
        have : a.1 ≠ u.1 + 1 := fun h => ha2 (Fin.ext h)
        dsimp at habv; omega
    · by_cases ha2 : a = i1 <;> by_cases hb2 : b = i1
      · exact ha2.trans hb2.symm
      · rw [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at habv
        have h1 : a.1 ≠ u.1 + 1 := fun h => ha2 (Fin.ext h)
        have h2 : b.1 ≠ u.1 + 1 := fun h => hb2 (Fin.ext h)
        dsimp at habv; exact Fin.ext (by omega)
  let A_list : List (Fin (m + 1) × ℕ) :=
    ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).flatMap fun v =>
      ((I v).1.sort (· ≤ ·)).map fun a => (Fin.castSucc v, a)
  let B_list : List (Fin (m + 1) × ℕ) :=
    ((List.finRange m).filter (fun v => decide (u.1 < v.1))).flatMap fun v =>
      ((I v).1.sort (· ≤ ·)).map fun a => (Fin.castSucc v, a)
  let C_list : List (Fin (m + 1) × ℕ) :=
    (w.1.sort (· ≤ ·)).map fun a => (Fin.last m, a)
  obtain ⟨hfr_m, hfr_m1, hsort_gt⟩ := finRange_split_le_gt m u
  have hall_eq : allVerts = A_list ++ B_list ++ C_list := by
    unfold allVerts cauchyVerts
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
    simp only [Fin.lastCases_last, List.flatMap_map, Fin.lastCases_castSucc]
    congr 1
    rw [hfr_m, List.flatMap_append]
  have hblk_eq : (cauchyVerts I_blk).map (fun p => (permIdx p.1, p.2)) = A_list ++ C_list ++ B_list := by
    unfold cauchyVerts
    rw [List.map_flatMap, hfr_m1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    congr 1
    · congr 1
      · rw [List.flatMap_map]
        refine List.flatMap_congr fun v hv => ?_
        have hvu : v.1 ≤ u.1 := by simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
        have hne1 : Fin.castSucc v ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
        have hblk_v : blk (Fin.castSucc v) = v := by
          apply Fin.ext; dsimp only [blk]; simp only [Fin.val_castSucc]; rw [dif_pos hvu]
        have hperm_v : permIdx (Fin.castSucc v) = Fin.castSucc v := by
          apply Fin.ext; dsimp only [permIdx]; simp only [Fin.val_castSucc]; rw [dif_pos hvu]
        have hS_eq : (I_blk (Fin.castSucc v)).1 = (I v).1 := by
          dsimp only [I_blk]; rw [dif_neg hne1]; exact congrArg (fun v' => (I v').1) hblk_v
        simp only [List.map_map, hS_eq]
        refine List.map_congr_left fun a _ => ?_
        simp [hperm_v]
      · have hS_eq : (I_blk i1).1 = w.1 := by dsimp only [I_blk]; rw [dif_pos rfl]
        have hperm1 : permIdx i1 = Fin.last m := by
          dsimp only [permIdx, i1]; rw [dif_neg (by omega), dif_pos rfl]
        dsimp only [C_list]
        rw [List.map_map]
        have hI1 : ((I_blk ⟨u.1 + 1, by omega⟩).1.sort (· ≤ ·)) = (w.1.sort (· ≤ ·)) := by
          exact congrArg (fun S : Finset ℕ => S.sort (· ≤ ·)) hS_eq
        rw [hI1]
        refine List.map_congr_left fun a _ => ?_
        change (permIdx i1, a) = (Fin.last m, a)
        rw [hperm1]
    · rw [List.flatMap_map]
      refine List.flatMap_congr fun v hv => ?_
      have hvu : u.1 < v.1 := by simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
      have hne1 : Fin.succ v ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      have hblk_v : blk (Fin.succ v) = v := by
        apply Fin.ext; dsimp only [blk]
        rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]; simp
      have hperm_v : permIdx (Fin.succ v) = Fin.castSucc v := by
        apply Fin.ext; dsimp only [permIdx]
        rw [dif_neg (by simp; omega), dif_neg hne1]; simp
      have hS_eq : (I_blk (Fin.succ v)).1 = (I v).1 := by
        dsimp only [I_blk]; rw [dif_neg hne1]; exact congrArg (fun v' => (I v').1) hblk_v
      simp only [List.map_map, hS_eq]
      refine List.map_congr_left fun a _ => ?_
      simp [hperm_v]
  have hpf_pull : pfaffianList (cauchyPairEntry pts_orig) ((cauchyVerts I_blk).map fun p => (permIdx p.1, p.2)) =
      pfaffianList (cauchyPairEntry pts_blk) (cauchyVerts I_blk) := by
    let fmap : Fin (m + 1) × ℕ → Fin (m + 1) × ℕ := fun p => (permIdx p.1, p.2)
    have hgen : ∀ (l : List (Fin (m + 1) × ℕ)),
        pfaffianList (cauchyPairEntry pts_orig) (l.map fmap) =
        pfaffianList (cauchyPairEntry pts_blk) l := by
      intro l
      induction hn : l.length using Nat.strong_induction_on generalizing l with
      | _ n ih =>
        cases l with
        | nil => simp [pfaffianList]
        | cons hd tl =>
          cases tl with
          | nil => simp [pfaffianList]
          | cons hd2 tl2 =>
            simp only [List.map_cons]
            conv_lhs => unfold pfaffianList
            conv_rhs => unfold pfaffianList
            let ef : Fin ((hd2 :: tl2).map fmap).length ≃ Fin (hd2 :: tl2).length :=
              finCongr (List.length_map ..)
            refine Fintype.sum_equiv ef _ _ fun j => ?_
            have hj_lt : j.1 < (hd2 :: tl2).length := Nat.lt_of_lt_of_eq j.2 (List.length_map ..)
            have hlt : ((hd2 :: tl2).eraseIdx j.1).length < n := by
              have h1 := List.length_eraseIdx_of_lt hj_lt
              simp only [List.length_cons] at hn h1; omega
            have hmap2 : fmap hd2 :: tl2.map fmap = (hd2 :: tl2).map fmap := rfl
            simp only [hmap2, ef, finCongr_apply, Fin.val_cast, List.get_eq_getElem,
              List.getElem_map, List.eraseIdx_map]
            rw [ih _ hlt ((hd2 :: tl2).eraseIdx j.1) rfl]
            congr 2
            let y := (hd2 :: tl2)[j.1]'hj_lt
            change cauchyPairEntry pts_orig (permIdx hd.1, hd.2) (permIdx y.1, y.2) =
              cauchyPairEntry pts_blk hd y
            unfold cauchyPairEntry cauchyKernel
            by_cases hEq : hd.1 = y.1
            · simp [hEq]
            · have hEq' : permIdx hd.1 ≠ permIdx y.1 := fun h => hEq (hpinj h)
              simp [hEq, hEq', hpts_eq]
    exact hgen (cauchyVerts I_blk)
  have hB_len : B_list.length = ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card := by
    dsimp only [B_list]
    rw [List.length_flatMap, finset_sum_eq_sort_sum, ← hsort_gt]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp
  have hC_len : C_list.length = w.1.card := by simp [C_list]
  rw [hall_eq, pfaffianList_swap_mid _ (cauchyPairEntry_skew pts_orig), ← hblk_eq, hpf_pull,
      hB_len, hC_len, mul_comm (∑ v ∈ _, _)]
  congr 1
  simp [map_pow, map_neg, map_one]

private lemma single_species_laurent_at {K : Type} [Field K] {m : ℕ}
    (t : Fin m → K) (ht : Function.Injective t)
    (e : Fin m → ℕ) (g : ℕ)
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x)
    ∃ P_sp : Polynomial K,
      (P_sp = 0 ∨ P_sp.natDegree ≤ ∑ u : Fin m, (e u + g) / 2) ∧
      (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
        P_sp.eval s₀ =
          (∏ u : Fin m, (s₀ - t u) ^ ((e u + g) / 2)) *
          pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) allVerts) ∧
      (∀ (u : Fin m) (invD : PowerSeries K),
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2) : Polynomial K) :
          PowerSeries K) * invD = 1 →
        ∀ k : ℕ,
          PowerSeries.coeff k
            (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
          (-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card) *
          ∑ F : StrictPart (2 * k + (e u + g) % 2),
            (Classical.choose cauchy_cluster_fusion (2 * k + (e u + g) % 2) g (e u) (I u) w F : K) *
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun v => if v = u then 2 * k + (e u + g) % 2 else e v)
                (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
                  else ⟨(I v).1, by simp [hv, (I v).2]⟩))) := by
  intro m_snoc allVerts
  obtain ⟨P_sp, hdeg, hrat, hev⟩ := pfaffClearPoly t ht allVerts.length allVerts rfl
  have hen := energyAt_cauchyVerts_snoc I w
  have hcap_eq : ∀ u : Fin m, capOf allVerts u = (e u + g) / 2 := fun u => by
    unfold capOf; rw [hen.1 u, hen.2]
  simp_rw [hcap_eq] at hdeg hrat hev
  refine ⟨P_sp, hdeg, hev, ?_⟩
  intro u invD hinvD k
  have hcard_par : ∀ {d : ℕ} (S : StrictPart d), S.1.card % 2 = d % 2 := fun S => by
    have hsum := S.2
    have h1 : (∑ i ∈ S.1, (2 * i + 1)) % 2 = S.1.card % 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    omega
  let h_tot : ℕ := (∑ v : Fin m, e v) + g
  by_cases hodd : h_tot % 2 = 1
  · have hlen_all : allVerts.length % 2 = 1 := by
      have hlen_eq : allVerts.length = (∑ v : Fin m, (I v).1.card) + w.1.card := by
        unfold allVerts cauchyVerts
        rw [List.length_flatMap, list_sum_eq_fin_sum]
        let fLen : Fin (m + 1) → ℕ := fun x =>
          (((Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
            ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.sort (· ≤ ·)).map
            (fun a => (x, a))).length
        have hl : ((List.finRange (m + 1)).map fLen).length = m + 1 := by simp
        change (∑ i : Fin ((List.finRange (m + 1)).map fLen).length, ((List.finRange (m + 1)).map fLen).get i) = _
        rw [Fintype.sum_equiv (finCongr hl) _ (fun x : Fin (m + 1) =>
            (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
              ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.card)
            (fun i => by
              simp only [fLen, List.get_eq_getElem, List.getElem_map, List.length_map,
                Finset.length_sort]
              have hidx : (List.finRange (m + 1))[i.1]'(by simp only [List.length_finRange]; exact Nat.lt_of_lt_of_eq i.2 hl) =
                  (finCongr hl) i := Fin.ext (by simp [finCongr_apply])
              exact congrArg (fun x : Fin (m + 1) =>
                (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
                  ⟨w.1, by simp [m_snoc, w.2]⟩
                  (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.card) hidx)]
        rw [Fin.sum_univ_castSucc]; simp
      have hsum_par : (∑ v : Fin m, (I v).1.card) % 2 = (∑ v : Fin m, e v) % 2 := by
        have hmod : ∀ s : Finset (Fin m), (∑ v ∈ s, (I v).1.card) % 2 = (∑ v ∈ s, e v) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have := hcard_par (I a); omega
        exact hmod Finset.univ
      have hw_par := hcard_par w
      omega
    have hPf0 : pfaffianList
        (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X)) allVerts = 0 :=
      local_conc_step1.2.1 _ _ hlen_all
    rw [hPf0, mul_zero] at hrat
    have hP0 : P_sp = 0 :=
      (IsFractionRing.injective (Polynomial K) (RatFunc K)) (by simpa using hrat)
    rw [hP0, Polynomial.zero_comp, Polynomial.coe_zero, zero_mul, map_zero]
    symm
    have hsum_rhs0 : ∀ F : StrictPart (2 * k + (e u + g) % 2),
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun v => if v = u then 2 * k + (e u + g) % 2 else e v)
            (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
              else ⟨(I v).1, by simp [hv, (I v).2]⟩)) = 0 := by
      intro F
      apply local_conc_step1.2.1
      unfold cauchyVerts
      rw [List.length_flatMap, list_sum_eq_fin_sum]
      let fLen2 : Fin m → ℕ := fun v =>
        (((if hv : v = u then (⟨F.1, by simp [hv, F.2]⟩ : StrictPart (if v = u then 2 * k + (e u + g) % 2 else e v))
          else ⟨(I v).1, by simp [hv, (I v).2]⟩).1.sort (· ≤ ·)).map fun a => (v, a)).length
      have hl : ((List.finRange m).map fLen2).length = m := by simp
      change (∑ i : Fin ((List.finRange m).map fLen2).length, ((List.finRange m).map fLen2).get i) % 2 = 1
      rw [Fintype.sum_equiv (finCongr hl) _ (fun v : Fin m =>
          (if v = u then F.1.card else (I v).1.card))
          (fun i => by
            simp only [fLen2, List.get_eq_getElem, List.getElem_map, List.length_map,
              Finset.length_sort]
            have hidx : (List.finRange m)[i.1]'(by simp only [List.length_finRange]; exact Nat.lt_of_lt_of_eq i.2 hl) =
                (finCongr hl) i := Fin.ext (by simp [finCongr_apply])
            rw [hidx]; split_ifs <;> rfl)]
      have hmod_F : F.1.card % 2 = (e u + g) % 2 := by have := hcard_par F; omega
      have hsum_er : (∑ v ∈ Finset.univ.erase u, (I v).1.card) % 2 =
          (∑ v ∈ Finset.univ.erase u, e v) % 2 := by
        have hmod : ∀ s : Finset (Fin m), (∑ v ∈ s, (I v).1.card) % 2 = (∑ v ∈ s, e v) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have := hcard_par (I a); omega
        exact hmod (Finset.univ.erase u)
      have h1 := Finset.add_sum_erase Finset.univ (fun v : Fin m => if v = u then F.1.card else (I v).1.card)
        (Finset.mem_univ u)
      have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u)
      have h3 : ∑ v ∈ Finset.univ.erase u, (if v = u then F.1.card else (I v).1.card) =
          ∑ v ∈ Finset.univ.erase u, (I v).1.card :=
        Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
      rw [if_pos rfl, h3] at h1
      omega
    simp [hsum_rhs0]
  · have heven : h_tot % 2 = 0 := by omega
    let blk : Fin (m + 1) → Fin m := fun i =>
      if h1 : i.1 ≤ u.1 then ⟨i.1, by omega⟩
      else if _h2 : i.1 = u.1 + 1 then u
      else ⟨i.1 - 1, by omega⟩
    have hblk_mono : Monotone blk := by
      intro i j hij; change (blk i).1 ≤ (blk j).1
      dsimp only [blk]; split_ifs <;> simp <;> omega
    let i0 : Fin (m + 1) := ⟨u.1, by omega⟩
    let i1 : Fin (m + 1) := ⟨u.1 + 1, by omega⟩
    let α : Fin (m + 1) → K := fun i => if i = i1 then 1 else 0
    have hα : ∀ a b : Fin (m + 1), blk a = blk b → a ≠ b → α a ≠ α b := by
      intro a b hab hne
      have habv : (blk a).1 = (blk b).1 := congrArg Fin.val hab
      dsimp only [blk] at habv
      by_cases ha1 : a = i1
      · have hb1 : b ≠ i1 := fun h => hne (ha1.trans h.symm); simp [α, ha1, hb1]
      · by_cases hb1 : b = i1
        · simp [α, ha1, hb1]
        · exfalso
          have ha_ne : a.1 ≠ u.1 + 1 := fun h => ha1 (Fin.ext h)
          have hb_ne : b.1 ≠ u.1 + 1 := fun h => hb1 (Fin.ext h)
          split_ifs at habv <;> simp at habv <;> apply hne <;> apply Fin.ext <;> omega
    let h_blk : Fin (m + 1) → ℕ := fun i => if i = i1 then g else e (blk i)
    have hh_sum : ∑ i : Fin (m + 1), h_blk i = h_tot := by
      have h1 := Finset.add_sum_erase Finset.univ h_blk (Finset.mem_univ i1)
      rw [← h1]
      have hi1_val : h_blk i1 = g := by simp [h_blk]
      rw [hi1_val, add_comm]; dsimp only [h_tot]; congr 1
      let eFin : Fin m ≃ ↥(Finset.univ.erase i1) :=
        { toFun := fun v =>
            if h : v.1 ≤ u.1 then
              ⟨⟨v.1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; simp [i1] at this; omega, Finset.mem_univ _⟩⟩
            else
              ⟨⟨v.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; simp [i1] at this; omega, Finset.mem_univ _⟩⟩
          invFun := fun x => blk x.1
          left_inv := fun v => by
            apply Fin.ext
            by_cases h : v.1 ≤ u.1
            · dsimp only; rw [dif_pos h]; dsimp only [blk]; rw [dif_pos h]
            · dsimp only; rw [dif_neg h]; dsimp only [blk]
              rw [dif_neg (by omega), dif_neg (by omega)]; simp
          right_inv := fun ⟨x, hx⟩ => by
            have hne : x.1 ≠ u.1 + 1 := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            apply Subtype.ext; apply Fin.ext
            dsimp only [blk]
            by_cases h : x.1 ≤ u.1
            · rw [dif_pos h]; dsimp only; rw [dif_pos h]
            · rw [dif_neg h, dif_neg hne]; dsimp only
              rw [dif_neg (by omega)]; dsimp only; omega }
      rw [← Finset.sum_coe_sort (Finset.univ.erase i1)]
      refine (Fintype.sum_equiv eFin _ _ fun v => ?_).symm
      have hne1 : (eFin v).1 ≠ i1 := Finset.ne_of_mem_erase (eFin v).2
      have hblk_v : blk (eFin v).1 = v := eFin.left_inv v
      simp [h_blk, hne1, hblk_v]
    obtain ⟨ε_perm, I_fus, _, hε_mono, hsing, hpair, hcf_rat⟩ :=
      (Classical.choose_spec cauchy_cluster_fusion).1 K blk α hα h_blk
    have hε1 : ε_perm = 1 := hε_mono hblk_mono
    obtain ⟨hQ0, _, P_cf, hP_cf⟩ := hcf_rat t ht
    let I_blk : ∀ i : Fin (m + 1), StrictPart (h_blk i) := fun i =>
      if h : i = i1 then ⟨w.1, by simp [h_blk, h, w.2]⟩
      else ⟨(I (blk i)).1, by simp [h_blk, h, (I (blk i)).2]⟩
    obtain ⟨hPcf_rat, _, hPcf_ps⟩ := hP_cf I_blk
    have hrat_shift := congrArg (shiftRat (t u)) hrat
    rw [shiftRat_algebraMap, map_mul, map_prod] at hrat_shift
    have hprod_shift :
        (∏ v : Fin m, shiftRat (t u) (algebraMap (Polynomial K) (RatFunc K)
          ((Polynomial.X - Polynomial.C (t v)) ^ ((e v + g) / 2)))) =
        algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.X ^ ((e u + g) / 2) *
            ∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), map_mul, map_prod]
      congr 1
      · rw [shiftRat_algebraMap, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp]
        congr 1; simp
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [shiftRat_algebraMap, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp, map_sub]
        congr 1; ring
    rw [hprod_shift] at hrat_shift
    have hpf_shift :
        shiftRat (t u) (pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X)) allVerts) =
        pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts := by
      rw [local_conc_step1.2.2.1 (shiftRat (t u))]
      have hfun : (fun x y => shiftRat (t u)
          (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X) x y)) =
          cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u))) := by
        funext x y
        rw [cauchyPairEntry_map_ringHom]
        congr 1; funext j
        cases j using Fin.lastCases with
        | last => simp [shiftRat_X]
        | cast v => simp [shiftRat_C]
      rw [hfun]
    rw [hpf_shift] at hrat_shift
    have hpf_swap := single_species_block_swap t e g I w u
    let σ_u : K := (-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card)
    let Q_cf : Polynomial K :=
      ∏ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Fin (m + 1) => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
        (Polynomial.C (t (blk x.1) - t (blk x.2)) +
          Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin (m + 1), h_blk i) / 2)
    let D_no_u : Polynomial K :=
      ∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2)
    have hpi_le : (e u + g) / 2 ≤ h_tot / 2 := by
      have hle : e u ≤ ∑ v : Fin m, e v :=
        Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    let shift : ℕ := h_tot / 2 - (e u + g) / 2
    have hshift_add : shift + (e u + g) / 2 = (∑ i : Fin (m + 1), h_blk i) / 2 := by
      rw [hh_sum]; omega
    have hpoly_eq :
        Q_cf * Polynomial.X ^ shift * P_sp.comp (Polynomial.X + Polynomial.C (t u)) =
        D_no_u * (Polynomial.C σ_u * P_cf I_blk) := by
      apply IsFractionRing.injective (Polynomial K) (RatFunc K)
      simp only [map_mul, map_pow]
      have hpf_swap' :
          pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts =
          RatFunc.C σ_u *
            pfaffianList (cauchyPairEntry fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i))
              (cauchyVerts I_blk) := hpf_swap
      have hPcf_rat' :
          algebraMap (Polynomial K) (RatFunc K) (P_cf I_blk) =
          algebraMap (Polynomial K) (RatFunc K) Q_cf *
            (RatFunc.X : RatFunc K) ^ ((∑ i : Fin (m + 1), h_blk i) / 2) *
            pfaffianList (cauchyPairEntry fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i))
              (cauchyVerts I_blk) := hPcf_rat
      have hrat_shift' :
          algebraMap (Polynomial K) (RatFunc K) (P_sp.comp (Polynomial.X + Polynomial.C (t u))) =
          (RatFunc.X : RatFunc K) ^ ((e u + g) / 2) * algebraMap (Polynomial K) (RatFunc K) D_no_u *
            pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts := by
        rw [hrat_shift, map_mul, map_pow]; rfl
      rw [hrat_shift', hpf_swap', hPcf_rat']
      have hX_eq : (algebraMap (Polynomial K) (RatFunc K) Polynomial.X : RatFunc K) = RatFunc.X := rfl
      have hC_eq : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C σ_u) = RatFunc.C σ_u := rfl
      rw [hX_eq, hC_eq]
      have hXpow : (RatFunc.X : RatFunc K) ^ shift * (RatFunc.X : RatFunc K) ^ ((e u + g) / 2) =
          (RatFunc.X : RatFunc K) ^ ((∑ i : Fin (m + 1), h_blk i) / 2) := by
        rw [← pow_add, hshift_add]
      rw [← hXpow]; ring
    have hps_eq :
        (PowerSeries.X : PowerSeries K) ^ shift *
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
        PowerSeries.C σ_u *
          PowerSeries.mk (fun n : ℕ =>
            (ε_perm : K) *
              ∑ f : Fin m → Fin (2 * n + 1),
                if ∑ j : Fin m, (f j).1 = 2 * n then
                  ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                    pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                      ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                else 0) := by
      have h1 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hpoly_eq
      simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C] at h1
      rw [hPcf_ps] at h1
      have hQunit : IsUnit (Q_cf : PowerSeries K) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        exact isUnit_iff_ne_zero.mpr hQ0
      obtain ⟨uQ, huQ⟩ := hQunit
      have h2 := congrArg (fun x => ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * x * invD) h1
      have hD_inv : (D_no_u : PowerSeries K) * invD = 1 := hinvD
      have hL : ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
          ((Q_cf : PowerSeries K) * (PowerSeries.X : PowerSeries K) ^ shift *
            ((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K)) * invD =
          (PowerSeries.X : PowerSeries K) ^ shift *
            (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) := by
        calc _ = (((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (Q_cf : PowerSeries K)) *
                ((PowerSeries.X : PowerSeries K) ^ shift *
                  (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD)) := by ring
          _ = _ := by rw [← huQ, Units.inv_mul, one_mul]
      have hR : ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
          ((D_no_u : PowerSeries K) * (PowerSeries.C σ_u * ((Q_cf : PowerSeries K) *
            PowerSeries.mk (fun n : ℕ =>
              (ε_perm : K) *
                ∑ f : Fin m → Fin (2 * n + 1),
                  if ∑ j : Fin m, (f j).1 = 2 * n then
                    ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                      pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                        ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                  else 0)))) * invD =
          PowerSeries.C σ_u *
            PowerSeries.mk (fun n : ℕ =>
              (ε_perm : K) *
                ∑ f : Fin m → Fin (2 * n + 1),
                  if ∑ j : Fin m, (f j).1 = 2 * n then
                    ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                      pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                        ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                  else 0) := by
        calc _ = (((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (Q_cf : PowerSeries K)) *
                ((D_no_u : PowerSeries K) * invD) *
                (PowerSeries.C σ_u * PowerSeries.mk _) := by ring
          _ = _ := by rw [← huQ, Units.inv_mul, hD_inv, one_mul, one_mul]
      rw [hL, hR] at h2
      exact h2
    have hcoeff := congrArg (PowerSeries.coeff (shift + k)) hps_eq
    have hLHS_c : PowerSeries.coeff (shift + k)
        ((PowerSeries.X : PowerSeries K) ^ shift *
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD)) =
        PowerSeries.coeff k
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (shift, k)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have := Finset.mem_antidiagonal.mp hab
        rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne (Prod.ext h (by omega))), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    rw [hLHS_c, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hε1, Int.cast_one, one_mul] at hcoeff
    rw [hcoeff]
    congr 1
    have hsing_j : ∀ (j : Fin m), j ≠ u →
        ∀ (fj : ℕ) (Ej : StrictPart fj),
          I_fus j fj (fun i => I_blk i.1) Ej = if Ej.1 = (I j).1 then 1 else 0 := by
      intro j hju fj Ej
      let j0 : Fin (m + 1) := if h : j.1 < u.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hj0_ne : j0 ≠ i1 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [j0, i1] at hv
        by_cases hlt : j.1 < u.1
        · rw [dif_pos hlt] at hv; dsimp at hv; omega
        · rw [dif_neg hlt] at hv; dsimp at hv; exact hju (Fin.ext (by omega))
      have hsing_cond : ∀ i : Fin (m + 1), blk i = j ↔ i = j0 := by
        intro i
        constructor
        · intro hi
          have hiv : (blk i).1 = j.1 := congrArg Fin.val hi
          dsimp only [blk] at hiv
          apply Fin.ext; dsimp only [j0]
          by_cases hlt : j.1 < u.1
          · rw [dif_pos hlt]; dsimp only
            by_cases hi1 : i.1 ≤ u.1
            · rw [dif_pos hi1] at hiv; exact hiv
            · by_cases hi2 : i.1 = u.1 + 1
              · rw [dif_neg hi1, dif_pos hi2] at hiv; exact (hju (Fin.ext hiv.symm)).elim
              · rw [dif_neg hi1, dif_neg hi2] at hiv; dsimp at hiv; omega
          · rw [dif_neg hlt]; dsimp only
            by_cases hi1 : i.1 ≤ u.1
            · rw [dif_pos hi1] at hiv; dsimp at hiv; omega
            · by_cases hi2 : i.1 = u.1 + 1
              · rw [dif_neg hi1, dif_pos hi2] at hiv; exact (hju (Fin.ext hiv.symm)).elim
              · rw [dif_neg hi1, dif_neg hi2] at hiv; dsimp at hiv; omega
        · rintro rfl
          apply Fin.ext; dsimp only [blk, j0]
          by_cases hlt : j.1 < u.1
          · rw [dif_pos hlt, dif_pos (by dsimp; omega)]
          · rw [dif_neg hlt, dif_neg (by dsimp; omega), dif_neg (by dsimp; intro h; exact hju (Fin.ext (by omega)))]; simp
      have hα0 : α j0 = 0 := by simp [α, hj0_ne]
      have h1 := hsing j j0 hsing_cond hα0 fj (fun i => I_blk i.1) Ej
      have hbj : blk j0 = j := (hsing_cond j0).mpr rfl
      have hIblk : (I_blk j0).1 = (I j).1 := by
        dsimp only [I_blk]; rw [dif_neg hj0_ne]; exact congrArg (fun v' => (I v').1) hbj
      simpa [hIblk] using h1
    have hpair_u : ∀ (fu : ℕ) (Eu : StrictPart fu),
        I_fus u fu (fun i => I_blk i.1) Eu =
          (Classical.choose cauchy_cluster_fusion fu g (e u) (I u) w Eu : K) := by
      intro fu Eu
      have hpair_cond : ∀ i : Fin (m + 1), blk i = u ↔ i = i0 ∨ i = i1 := by
        intro i
        constructor
        · intro hi
          have hiv : (blk i).1 = u.1 := congrArg Fin.val hi
          dsimp only [blk] at hiv
          by_cases h1 : i.1 ≤ u.1
          · simp [h1] at hiv; exact Or.inl (Fin.ext hiv)
          · by_cases h2 : i.1 = u.1 + 1
            · exact Or.inr (Fin.ext h2)
            · simp [h1, h2] at hiv; omega
        · rintro (rfl | rfl)
          · apply Fin.ext; simp [blk, i0]
          · apply Fin.ext; dsimp only [blk, i1]; simp
      have hlt01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
      have hi0_ne : i0 ≠ i1 := ne_of_lt hlt01
      have hα0 : α i0 = 0 := by simp [α, hi0_ne]
      have hα1 : α i1 = 1 := by simp [α]
      have h0 := hpair u i0 i1 hlt01 hpair_cond hα0 hα1 fu (fun i => I_blk i.1) Eu
      have hblk0 : blk i0 = u := (hpair_cond i0).mpr (Or.inl rfl)
      have hh0 : h_blk i0 = e u := by dsimp only [h_blk]; rw [if_neg hi0_ne, hblk0]
      have hh1 : h_blk i1 = g := by simp [h_blk]
      have hcast : ∀ (h1 h0 : ℕ) (h1e : h1 = g) (h0e : h0 = e u)
          (a' : StrictPart h0) (x' : StrictPart h1),
          a'.1 = (I u).1 → x'.1 = w.1 →
          Classical.choose cauchy_cluster_fusion fu h1 h0 a' x' Eu =
            Classical.choose cauchy_cluster_fusion fu g (e u) (I u) w Eu := by
        intro h1 h0 h1e h0e a' x' ha hx
        subst h1e; subst h0e
        have ha' : a' = I u := Subtype.ext ha
        have hx' : x' = w := Subtype.ext hx
        rw [ha', hx']
      rw [h0]; congr 1
      exact hcast (h_blk i1) (h_blk i0) hh1 hh0 (I_blk i0) (I_blk i1)
        (by dsimp only [I_blk]; rw [dif_neg hi0_ne]; exact congrArg (fun v' => (I v').1) hblk0)
        (by dsimp only [I_blk]; rw [dif_pos rfl])
    let eu_tgt : ℕ := 2 * k + (e u + g) % 2
    have hsum_tgt : (∑ j : Fin m, if j = u then eu_tgt else e j) = 2 * (shift + k) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin m => if j = u then eu_tgt else e j)
        (Finset.mem_univ u)
      have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u)
      have h3 : ∑ j ∈ Finset.univ.erase u, (if j = u then eu_tgt else e j) =
          ∑ j ∈ Finset.univ.erase u, e j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [if_pos rfl, h3] at h1
      dsimp only [eu_tgt, shift, h_tot] at h1 ⊢; omega
    have hlt_tgt : ∀ j : Fin m, (if j = u then eu_tgt else e j) < 2 * (shift + k) + 1 := fun j => by
      have := Finset.single_le_sum (f := fun j : Fin m => if j = u then eu_tgt else e j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let f_tgt : Fin m → Fin (2 * (shift + k) + 1) := fun j =>
      ⟨if j = u then eu_tgt else e j, hlt_tgt j⟩
    rw [Finset.sum_eq_single f_tgt]
    · rw [if_pos hsum_tgt]
      let mkE : StrictPart eu_tgt → (∀ j : Fin m, StrictPart (f_tgt j).1) := fun F j =>
        if hj : j = u then ⟨F.1, by simp [f_tgt, hj, F.2]⟩
        else ⟨(I j).1, by simp [f_tgt, hj, (I j).2]⟩
      have hmkE_inj : Function.Injective mkE := fun F₁ F₂ h => by
        have h1 := congrFun h u
        dsimp only [mkE] at h1; rw [dif_pos rfl, dif_pos rfl] at h1
        exact Subtype.ext (congrArg (fun S : StrictPart (f_tgt u).1 => S.1) h1)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkE))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hmkE_inj h)]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
        have hprod1 : ∏ j ∈ Finset.univ.erase u, I_fus j (f_tgt j).1 (fun i => I_blk i.1) (mkE F j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hne := Finset.ne_of_mem_erase hj
            rw [hsing_j j hne, if_pos (by dsimp only [mkE]; rw [dif_neg hne])]
        rw [hprod1, mul_one]
        have hpair_F : I_fus u (f_tgt u).1 (fun i => I_blk i.1) (mkE F u) =
            (Classical.choose cauchy_cluster_fusion eu_tgt g (e u) (I u) w F : K) := by
          have hf_u : (f_tgt u).1 = eu_tgt := by simp [f_tgt]
          have hcast : ∀ (d : ℕ) (hd : d = eu_tgt) (Eu : StrictPart d), Eu.1 = F.1 →
              I_fus u d (fun i => I_blk i.1) Eu =
                (Classical.choose cauchy_cluster_fusion eu_tgt g (e u) (I u) w F : K) := by
            intro d hd Eu hEu; subst hd
            have hEq : Eu = F := Subtype.ext hEu
            rw [hEq]; exact hpair_u eu_tgt F
          exact hcast (f_tgt u).1 hf_u (mkE F u) (by dsimp only [mkE]; rw [dif_pos rfl])
        rw [hpair_F, mul_comm]
      · intro E _ hnot
        have hex : ∃ j : Fin m, j ≠ u ∧ (E j).1 ≠ (I j).1 := by
          by_contra hall; push Not at hall
          apply hnot
          have hEu_sum : ∑ i ∈ (E u).1, (2 * i + 1) = eu_tgt := by
            have := (E u).2; simpa [f_tgt] using this
          refine Finset.mem_image.mpr ⟨⟨(E u).1, hEu_sum⟩, Finset.mem_univ _, funext fun j => ?_⟩
          apply Subtype.ext
          by_cases hj : j = u
          · subst hj; dsimp only [mkE]; rw [dif_pos rfl]
          · dsimp only [mkE]; rw [dif_neg hj]; exact (hall j hj).symm
        obtain ⟨j, hju, hEne⟩ := hex
        have h0 : ∏ j' : Fin m, I_fus j' (f_tgt j').1 (fun i => I_blk i.1) (E j') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hsing_j j hju, if_neg hEne])
        rw [h0, mul_zero]
    · intro f _ hne
      split_ifs with hsum_f
      · refine Finset.sum_eq_zero fun E _ => ?_
        have hex : ∃ j : Fin m, j ≠ u ∧ (E j).1 ≠ (I j).1 := by
          by_contra hall; push Not at hall
          apply hne; funext j; apply Fin.ext
          have hother : ∀ v : Fin m, v ≠ u → (f v).1 = e v := fun v hv => by
            rw [← (E v).2, hall v hv, (I v).2]
          by_cases hju : j = u
          · rw [hju]
            have h1 := Finset.add_sum_erase Finset.univ (fun v : Fin m => (f v).1) (Finset.mem_univ u)
            have h2 := Finset.add_sum_erase Finset.univ (fun v : Fin m => (f_tgt v).1) (Finset.mem_univ u)
            have h3 : ∑ v ∈ Finset.univ.erase u, (f v).1 = ∑ v ∈ Finset.univ.erase u, (f_tgt v).1 :=
              Finset.sum_congr rfl fun v hv => by
                have hne_v := Finset.ne_of_mem_erase hv
                simp [f_tgt, hne_v, hother v hne_v]
            have h4 : ∑ v : Fin m, (f_tgt v).1 = 2 * (shift + k) := hsum_tgt
            omega
          · simp [f_tgt, hju, hother j hju]
        obtain ⟨j, hju, hEne⟩ := hex
        have h0 : ∏ j' : Fin m, I_fus j' (f j').1 (fun i => I_blk i.1) (E j') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hsing_j j hju, if_neg hEne])
        rw [h0, mul_zero]
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma coeff_prod_powerSeries {K : Type} [CommRing K] {n : ℕ}
    (f : Fin n → PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (∏ i : Fin n, f i) =
      ∑ c : Fin n → Fin (k + 1),
        if ∑ i : Fin n, (c i).1 = k then ∏ i : Fin n, PowerSeries.coeff (c i).1 (f i) else 0 := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {Fin.elim0} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  | succ n ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    -- Reindex `(a, b) ∈ antidiagonal k` + `c' : Fin n → Fin (b + 1)` into `c : Fin (n + 1) → Fin (k + 1)`
    have hRHS_split :
        (∑ c : Fin (n + 1) → Fin (k + 1),
          if ∑ i : Fin (n + 1), (c i).1 = k then ∏ i : Fin (n + 1), PowerSeries.coeff (c i).1 (f i) else 0) =
        ∑ a : Fin (k + 1), ∑ c' : Fin n → Fin (k + 1),
          if a.1 + ∑ i : Fin n, (c' i).1 = k then
            PowerSeries.coeff a.1 (f 0) * ∏ i : Fin n, PowerSeries.coeff (c' i).1 (f i.succ)
          else 0 := by
      let eCons : (Fin (k + 1) × (Fin n → Fin (k + 1))) ≃ (Fin (n + 1) → Fin (k + 1)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun c => (c 0, fun i => c i.succ)
          left_inv := fun ⟨a, c'⟩ => Prod.ext rfl (funext fun i => rfl)
          right_inv := fun c => funext fun i => by cases i using Fin.cases <;> rfl }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eCons _ _ fun ⟨a, c'⟩ => ?_).symm
      simp only [eCons, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hRHS_split, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    let emb : (Fin n → Fin (k - a.1 + 1)) → (Fin n → Fin (k + 1)) := fun c' i =>
      ⟨(c' i).1, by have := (c' i).2; omega⟩
    have hemb_inj : Function.Injective emb := fun c₁ c₂ h => funext fun i =>
      Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (congrFun h i))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hiff : (a.1 + ∑ i : Fin n, (c' i).1 = k) ↔ (∑ i : Fin n, (c' i).1 = k - a.1) := by
        have := a.2; omega
      simp only [emb, hiff]
      split_ifs <;> ring
    · intro c' _ hnot
      rw [if_neg]
      intro hsum
      apply hnot
      have hlt : ∀ i : Fin n, (c' i).1 < k - a.1 + 1 := fun i => by
        have hle := Finset.single_le_sum (f := fun i : Fin n => (c' i).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact Finset.mem_image.mpr ⟨fun i => ⟨(c' i).1, hlt i⟩, Finset.mem_univ _, funext fun i => Fin.ext rfl⟩


private lemma powerSeries_unit_inv {K : Type} [Field K] (q : Polynomial K) (hq : q.eval 0 ≠ 0) :
    ∃ invQ : PowerSeries K, (q : PowerSeries K) * invQ = 1 := by
  have hu : IsUnit (q : PowerSeries K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact isUnit_iff_ne_zero.mpr hq
  obtain ⟨u, hu⟩ := hu
  exact ⟨((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K), by rw [← hu, Units.mul_inv]⟩

private lemma powerSeries_inv_unique {K : Type} [CommRing K] {a b c : PowerSeries K}
    (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = (c * a) * b := by rw [mul_comm c a, hc]
    _ = c * (a * b) := by ring
    _ = c := by rw [hb, mul_one]


/-! ## Section 2: Single-species `R`-fold product Laurent expansion & sign/parity lemmas -/

private lemma finset_card_mod2 (s : Finset ℕ) :
    s.card % 2 = (∑ i ∈ s, (2 * i + 1)) % 2 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  omega

private lemma neg_one_pow_eq_of_mod2 {K : Type} [CommRing K] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : K) ^ a = (-1 : K) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := b), h]

private lemma sum_mod2_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    omega

private lemma single_species_sum_zero_of_bad {K : Type} [Field K] {m R : ℕ}
    (t : Fin m → K) (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow R (E u))
    (w : StrictPartPow R M) (u : Fin m) (E' : ℕ)
    (hbad : E' < (∑ sp : Fin R, ((∑ i ∈ (I u).1 sp, (2 * i + 1)) +
        (∑ i ∈ w.1 sp, (2 * i + 1))) % 2) ∨
      E' % 2 ≠ (∑ sp : Fin R, ((∑ i ∈ (I u).1 sp, (2 * i + 1)) +
        (∑ i ∈ w.1 sp, (2 * i + 1))) % 2) % 2) :
    (∑ F : StrictPartPow R E',
      (∏ sp : Fin R,
        (Classical.choose cauchy_cluster_fusion
          (∑ i ∈ F.1 sp, (2 * i + 1))
          (∑ i ∈ w.1 sp, (2 * i + 1))
          (∑ i ∈ (I u).1 sp, (2 * i + 1))
          ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
      (∏ sp : Fin R,
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1)
              else ∑ i ∈ (I v).1 sp, (2 * i + 1))
            (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
              else ⟨(I v).1 sp, by simp [hv]⟩)))) = 0 := by
  refine Finset.sum_eq_zero fun F _ => ?_
  have hex : ∃ sp : Fin R,
      ((∑ i ∈ F.1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1)) +
       (∑ i ∈ (I u).1 sp, (2 * i + 1))) % 2 = 1 := by
    by_contra hall; push Not at hall
    have hpar : ∀ sp : Fin R,
        (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 =
        ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2 := fun sp => by
      have := hall sp; omega
    rcases hbad with hlt | hne
    · have hle : ∀ sp : Fin R,
          ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2 ≤
            ∑ i ∈ F.1 sp, (2 * i + 1) := fun sp => by
        have := hpar sp; omega
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun sp _ => hle sp
      rw [F.2] at hsum_le; omega
    · have hmod := sum_mod2_eq Finset.univ (fun sp => ∑ i ∈ F.1 sp, (2 * i + 1))
        (fun sp => ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2)
        (fun sp _ => by rw [hpar sp, Nat.mod_mod])
      rw [F.2] at hmod; exact hne hmod
  obtain ⟨sp, hsp⟩ := hex
  have hzero := local_conc_step3.2.1 _ _ _ ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ hsp
  rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by simp [hzero]), zero_mul]

private lemma single_species_product_laurent_at {K : Type} [Field K] {m R : ℕ}
    (t : Fin m → K) (ht : Function.Injective t)
    (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow R (E u))
    (w : StrictPartPow R M) :
    let e_sp : Fin R → Fin m → ℕ := fun sp u => ∑ i ∈ (I u).1 sp, (2 * i + 1)
    let g_sp : Fin R → ℕ := fun sp => ∑ i ∈ w.1 sp, (2 * i + 1)
    let π_tot : Fin m → ℕ := fun u => ∑ sp : Fin R, (e_sp sp u + g_sp sp) / 2
    let δ_tot : Fin m → ℕ := fun u => ∑ sp : Fin R, (e_sp sp u + g_sp sp) % 2
    ∃ P_prod : Polynomial K,
      (P_prod = 0 ∨ P_prod.natDegree ≤ ∑ u : Fin m, π_tot u) ∧
      (∀ u : Fin m, 2 * π_tot u + δ_tot u = E u + M) ∧
      (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
        P_prod.eval s₀ =
          (∏ u : Fin m, (s₀ - t u) ^ (π_tot u)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀))
              (cauchyVerts
                (m := fun x => Fin.lastCases (g_sp sp) (e_sp sp) x)
                (fun x => Fin.lastCases
                  (motive := fun x => StrictPart (Fin.lastCases (g_sp sp) (e_sp sp) x))
                  ⟨w.1 sp, by simp [g_sp]⟩ (fun u => ⟨(I u).1 sp, by simp [e_sp]⟩) x)))) ∧
      (∀ (u : Fin m) (invD : PowerSeries K),
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) :
          PowerSeries K) * invD = 1 →
        ∀ k : ℕ,
          PowerSeries.coeff k
            (((P_prod.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
          (-1 : K) ^ (∑ sp : Fin R, ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
              (g_sp sp % 2) * (e_sp sp v % 2)) *
          ∑ F : StrictPartPow R (2 * k + δ_tot u),
            (∏ sp : Fin R,
              (Classical.choose cauchy_cluster_fusion
                (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
                ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
                  (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                    else ⟨(I v).1 sp, by simp [hv, e_sp]⟩)))) := by
  intro e_sp g_sp π_tot δ_tot
  choose P_sp hdeg_sp hev_sp hcoeff_sp using fun sp : Fin R =>
    single_species_laurent_at t ht (e_sp sp) (g_sp sp) (fun u => ⟨(I u).1 sp, rfl⟩) ⟨w.1 sp, rfl⟩
  refine ⟨∏ sp : Fin R, P_sp sp, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : (∏ sp : Fin R, P_sp sp) = 0
    · exact Or.inl h0
    · right
      have hne : ∀ sp : Fin R, P_sp sp ≠ 0 := fun sp h => h0 (Finset.prod_eq_zero (Finset.mem_univ sp) h)
      calc (∏ sp : Fin R, P_sp sp).natDegree
          ≤ ∑ sp : Fin R, (P_sp sp).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ sp : Fin R, ∑ u : Fin m, (e_sp sp u + g_sp sp) / 2 :=
            Finset.sum_le_sum fun sp _ => (hdeg_sp sp).resolve_left (hne sp)
        _ = ∑ u : Fin m, π_tot u := Finset.sum_comm
  · intro u
    calc 2 * π_tot u + δ_tot u
        = ∑ sp : Fin R, (2 * ((e_sp sp u + g_sp sp) / 2) + (e_sp sp u + g_sp sp) % 2) := by
            dsimp only [π_tot, δ_tot]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ sp : Fin R, (e_sp sp u + g_sp sp) :=
            Finset.sum_congr rfl fun sp _ => Nat.div_add_mod _ 2
      _ = (∑ sp : Fin R, e_sp sp u) + ∑ sp : Fin R, g_sp sp := Finset.sum_add_distrib
      _ = E u + M := by rw [(I u).2, w.2]
  · intro s₀ hs₀
    rw [Polynomial.eval_prod]
    simp_rw [hev_sp _ s₀ hs₀, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => by rw [← Finset.prod_pow_eq_pow_sum]
  · intro u invD hinvD k
    have hD_sp_ne0 : ∀ sp : Fin R,
        (∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K).eval 0 ≠ 0 := by
      intro sp; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun v hv => by
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
    choose invD_sp hinvD_sp using fun sp => powerSeries_unit_inv _ (hD_sp_ne0 sp)
    have hinv_prod : invD = ∏ sp : Fin R, invD_sp sp := by
      apply powerSeries_inv_unique hinvD
      have hpoly_eq : (∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) =
          ∏ sp : Fin R, ∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun v _ => by rw [← Finset.prod_pow_eq_pow_sum]
      rw [hpoly_eq, poly_coe_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun sp _ => hinvD_sp sp
    let S_sp : Fin R → PowerSeries K := fun sp =>
      (((P_sp sp).comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_sp sp
    have hprod_ps :
        (((∏ sp : Fin R, P_sp sp).comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD =
        ∏ sp : Fin R, S_sp sp := by
      rw [Polynomial.prod_comp, poly_coe_prod, hinv_prod, ← Finset.prod_mul_distrib]
    rw [hprod_ps, coeff_prod_powerSeries]
    -- Pull the per-species reordering signs outside the `c`-sum
    have hsign_eq : (∏ sp : Fin R,
        (-1 : K) ^ ((w.1 sp).card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 sp).card)) =
        (-1 : K) ^ (∑ sp : Fin R, ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
          (g_sp sp % 2) * (e_sp sp v % 2)) := by
      rw [Finset.prod_pow_eq_pow_sum]
      refine neg_one_pow_eq_of_mod2 (sum_mod2_eq Finset.univ _ _ fun sp _ => ?_)
      rw [Finset.mul_sum]
      refine sum_mod2_eq _ _ _ fun v _ => ?_
      have h1 := finset_card_mod2 (w.1 sp)
      have h2 := finset_card_mod2 ((I v).1 sp)
      dsimp only [g_sp, e_sp]
      rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
    have hterm_c : ∀ c : Fin R → Fin (k + 1),
        (if ∑ sp : Fin R, (c sp).1 = k then ∏ sp : Fin R, PowerSeries.coeff (c sp).1 (S_sp sp) else 0) =
        (-1 : K) ^ (∑ sp : Fin R, ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
          (g_sp sp % 2) * (e_sp sp v % 2)) *
        (if ∑ sp : Fin R, (c sp).1 = k then
          ∏ sp : Fin R,
            ∑ F : StrictPart (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2),
              (Classical.choose cauchy_cluster_fusion (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)
                (g_sp sp) (e_sp sp u) ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ F : K) *
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun v => if v = u then 2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2 else e_sp sp v)
                  (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
                    else ⟨(I v).1 sp, by simp [hv, e_sp]⟩))
         else 0) := fun c => by
      split_ifs with hcs
      · simp_rw [S_sp, hcoeff_sp _ u (invD_sp _) (hinvD_sp _)]
        rw [Finset.prod_mul_distrib, hsign_eq]
      · simp
    simp_rw [hterm_c, ← Finset.mul_sum]
    congr 1
    -- Partition `StrictPartPow R (2 * k + δ_tot u)` by the per-species `c sp = (e'_sp - δ_sp) / 2`!
    let goodF : Finset (StrictPartPow R (2 * k + δ_tot u)) :=
      Finset.univ.filter fun F =>
        ∀ sp : Fin R, (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 = (e_sp sp u + g_sp sp) % 2
    have hdrop_bad :
        (∑ F : StrictPartPow R (2 * k + δ_tot u),
          (∏ sp : Fin R,
            (Classical.choose cauchy_cluster_fusion
              (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
              ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
                (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                  else ⟨(I v).1 sp, by simp [hv, e_sp]⟩)))) =
        ∑ F ∈ goodF,
          (∏ sp : Fin R,
            (Classical.choose cauchy_cluster_fusion
              (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
              ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
                (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                  else ⟨(I v).1 sp, by simp [hv, e_sp]⟩))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ goodF) fun F _ hnot => ?_
      have hbad : ∃ sp : Fin R, (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 ≠ (e_sp sp u + g_sp sp) % 2 := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨sp, hsp⟩ := hbad
      have hodd : ((∑ i ∈ F.1 sp, (2 * i + 1)) + g_sp sp + e_sp sp u) % 2 = 1 := by omega
      have hz := local_conc_step3.2.1 _ _ _ ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ hodd
      rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [g_sp, e_sp]; rw [hz]; simp), zero_mul]
    rw [hdrop_bad]
    let cOf' : StrictPartPow R (2 * k + δ_tot u) → Fin R → Fin (k + 1) := fun F sp =>
      ⟨min (((∑ i ∈ F.1 sp, (2 * i + 1)) - (e_sp sp u + g_sp sp) % 2) / 2) k,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hcOf'_spec : ∀ F ∈ goodF,
        (∀ sp : Fin R, 2 * (cOf' F sp).1 + (e_sp sp u + g_sp sp) % 2 = ∑ i ∈ F.1 sp, (2 * i + 1)) ∧
        (∑ sp : Fin R, (cOf' F sp).1) = k := by
      intro F hF
      have hpar := (Finset.mem_filter.mp hF).2
      have hle : ∀ sp : Fin R, (e_sp sp u + g_sp sp) % 2 ≤ ∑ i ∈ F.1 sp, (2 * i + 1) := fun sp => by
        have := hpar sp; omega
      have hsum_sub : ∑ sp : Fin R, ((∑ i ∈ F.1 sp, (2 * i + 1)) - (e_sp sp u + g_sp sp) % 2) = 2 * k := by
        have hadd : (∑ sp : Fin R, ((∑ i ∈ F.1 sp, (2 * i + 1)) - (e_sp sp u + g_sp sp) % 2)) + δ_tot u =
            2 * k + δ_tot u := by
          dsimp only [δ_tot]; rw [← Finset.sum_add_distrib]
          calc _ = ∑ sp : Fin R, ∑ i ∈ F.1 sp, (2 * i + 1) :=
                Finset.sum_congr rfl fun sp _ => Nat.sub_add_cancel (hle sp)
            _ = 2 * k + δ_tot u := F.2
        omega
      have hmin_eq : ∀ sp : Fin R,
          (cOf' F sp).1 = ((∑ i ∈ F.1 sp, (2 * i + 1)) - (e_sp sp u + g_sp sp) % 2) / 2 := fun sp => by
        dsimp only [cOf']
        have h1 := Finset.single_le_sum (f := fun sp' : Fin R =>
            (∑ i ∈ F.1 sp', (2 * i + 1)) - (e_sp sp' u + g_sp sp') % 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
        rw [hsum_sub] at h1
        exact Nat.min_eq_left (by omega)
      have h1 : ∀ sp : Fin R, 2 * (cOf' F sp).1 + (e_sp sp u + g_sp sp) % 2 = ∑ i ∈ F.1 sp, (2 * i + 1) := fun sp => by
        rw [hmin_eq sp]; have := hpar sp; omega
      refine ⟨h1, ?_⟩
      have h2 : 2 * (∑ sp : Fin R, (cOf' F sp).1) + δ_tot u = 2 * k + δ_tot u := by
        dsimp only [δ_tot]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        calc _ = ∑ sp : Fin R, ∑ i ∈ F.1 sp, (2 * i + 1) := Finset.sum_congr rfl fun sp _ => h1 sp
          _ = 2 * k + δ_tot u := F.2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := cOf') (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcsum : ∑ sp : Fin R, (c sp).1 = k
    · rw [if_pos hcsum, Fintype.prod_sum]
      refine Finset.sum_bij
        (fun (Ft : ∀ sp : Fin R, StrictPart (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)) _ =>
          ⟨fun sp => (Ft sp).1, by
            calc ∑ sp : Fin R, ∑ i ∈ (Ft sp).1, (2 * i + 1)
                = ∑ sp : Fin R, (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2) :=
                  Finset.sum_congr rfl fun sp _ => (Ft sp).2
              _ = 2 * (∑ sp : Fin R, (c sp).1) + δ_tot u := by
                  dsimp only [δ_tot]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = 2 * k + δ_tot u := by rw [hcsum]⟩)
        (fun Ft _ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun sp => ?_⟩, ?_⟩
          · rw [(Ft sp).2]; omega
          · funext sp; apply Fin.ext; dsimp only [cOf']
            rw [(Ft sp).2]
            have hle : (c sp).1 ≤ k := by
              have h1 := Finset.single_le_sum (f := fun sp' : Fin R => (c sp').1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
              omega
            have hdiv : (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2 - (e_sp sp u + g_sp sp) % 2) / 2 = (c sp).1 := by
              omega
            rw [hdiv, Nat.min_eq_left hle])
        (fun Ft₁ _ Ft₂ _ h => funext fun sp => Subtype.ext (congrFun (congrArg Subtype.val h) sp))
        (fun F hF => by
          obtain ⟨hFg, hc_eq⟩ := Finset.mem_filter.mp hF
          refine ⟨fun sp => ⟨F.1 sp, by rw [← hc_eq]; exact ((hcOf'_spec F hFg).1 sp).symm⟩,
            Finset.mem_univ _, Subtype.ext (funext fun _ => rfl)⟩)
        (fun Ft _ => by
          rw [Finset.prod_mul_distrib]
          congr 1
          · refine Finset.prod_congr rfl fun sp _ => ?_
            have hE_eq : ∑ i ∈ (Ft sp).1, (2 * i + 1) = 2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2 := (Ft sp).2
            have hcast : ∀ (d : ℕ) (hd : d = 2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)
                (G : StrictPart d), G.1 = (Ft sp).1 →
                (Classical.choose cauchy_cluster_fusion (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)
                  (g_sp sp) (e_sp sp u) ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ (Ft sp) : K) =
                (Classical.choose cauchy_cluster_fusion d (g_sp sp) (e_sp sp u)
                  ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ G : K) := by
              intro d hd G hG; subst hd; have : G = Ft sp := Subtype.ext hG; subst this; rfl
            exact hcast _ hE_eq ⟨(Ft sp).1, rfl⟩ rfl
          · refine Finset.prod_congr rfl fun sp _ => ?_
            congr 1; unfold cauchyVerts; congr 1; funext v
            by_cases hv : v = u <;> simp [hv])
    · rw [if_neg hcsum]
      symm
      refine Finset.sum_eq_zero fun F hF => ?_
      exfalso
      obtain ⟨hFg, hc_eq⟩ := Finset.mem_filter.mp hF
      have := (hcOf'_spec F hFg).2
      rw [hc_eq] at this
      exact hcsum this

private lemma twin_paired_product_laurent_from_single {K : Type} [Field K] {m R' : ℕ}
    (t : Fin m → K) (ht : Function.Injective t)
    (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow (2 * R') (E u))
    (w : StrictPartPow (2 * R') M)
    (hI_tw : ∀ (u : Fin m) (r : Fin R'),
      (∑ i ∈ (I u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ (I u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2)
    (hw_tw : ∀ r : Fin R',
      (∑ i ∈ w.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ w.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    let e_sp : Fin (2 * R') → Fin m → ℕ := fun sp u => ∑ i ∈ (I u).1 sp, (2 * i + 1)
    let g_sp : Fin (2 * R') → ℕ := fun sp => ∑ i ∈ w.1 sp, (2 * i + 1)
    let π_tot : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R'), (e_sp sp u + g_sp sp) / 2
    let δ_tot : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R'), (e_sp sp u + g_sp sp) % 2
    ∃ P_prod : Polynomial K,
      (P_prod = 0 ∨ P_prod.natDegree ≤ ∑ u : Fin m, π_tot u) ∧
      (∀ u : Fin m, 2 * π_tot u + δ_tot u = E u + M) ∧
      (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
        P_prod.eval s₀ =
          (∏ u : Fin m, (s₀ - t u) ^ (π_tot u)) *
          (∏ sp : Fin (2 * R'),
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀))
              (cauchyVerts
                (m := fun x => Fin.lastCases (g_sp sp) (e_sp sp) x)
                (fun x => Fin.lastCases
                  (motive := fun x => StrictPart (Fin.lastCases (g_sp sp) (e_sp sp) x))
                  ⟨w.1 sp, by simp [g_sp]⟩ (fun u => ⟨(I u).1 sp, by simp [e_sp]⟩) x)))) ∧
      (∀ (u : Fin m) (invD : PowerSeries K),
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) :
          PowerSeries K) * invD = 1 →
        ∀ k : ℕ,
          PowerSeries.coeff k
            (((P_prod.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
          ∑ F : StrictPartPow (2 * R') (2 * k + δ_tot u),
            if ∀ r : Fin R',
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R'),
                (Classical.choose cauchy_cluster_fusion
                  (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
                  ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R'),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
                    (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                      else ⟨(I v).1 sp, by simp [hv, e_sp]⟩)))
            else 0) := by
  intro e_sp g_sp π_tot δ_tot
  obtain ⟨P_prod, hdeg, hpar, hev, hcoeff⟩ := single_species_product_laurent_at t ht E M I w
  refine ⟨P_prod, hdeg, hpar, hev, fun u invD hinvD k => ?_⟩
  rw [hcoeff u invD hinvD k]
  -- Cancel twin-paired sign to `1`
  have hsign1 : (-1 : K) ^ (∑ sp : Fin (2 * R'), ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
      (g_sp sp % 2) * (e_sp sp v % 2)) = 1 := by
    let ePair : Fin R' × Fin 2 ≃ Fin (2 * R') :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
        left_inv := fun ⟨r, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun sp => Fin.ext (by dsimp; omega) }
    have hev_sum : (∑ sp : Fin (2 * R'), ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
        (g_sp sp % 2) * (e_sp sp v % 2)) % 2 = 0 := by
      rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine (sum_mod2_eq Finset.univ _ (fun _ => 0) fun r _ => ?_).trans (by simp)
      rw [Fin.sum_univ_two]
      have h1 : (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
          (g_sp ⟨2 * r.1, by omega⟩ % 2) * (e_sp ⟨2 * r.1, by omega⟩ v % 2)) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1),
          (g_sp ⟨2 * r.1 + 1, by omega⟩ % 2) * (e_sp ⟨2 * r.1 + 1, by omega⟩ v % 2) :=
        Finset.sum_congr rfl fun v _ => by
          have := hw_tw r; have := hI_tw v r; dsimp only [g_sp, e_sp]; rw [this, hw_tw r]
      have h0_eq : ePair (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [ePair])
      have h1_eq : ePair (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [ePair])
      rw [h0_eq, h1_eq, h1]; omega
    rw [neg_one_pow_eq_of_mod2 (b := 0) hev_sum, pow_zero]
  rw [hsign1, one_mul]
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs with htw
  · rfl
  · push Not at htw
    obtain ⟨r, hr⟩ := htw
    have hI := hI_tw u r; have hw' := hw_tw r
    have hodd : ((∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
          g_sp ⟨2 * r.1, by omega⟩ + e_sp ⟨2 * r.1, by omega⟩ u) % 2 = 1 ∨
        ((∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
          g_sp ⟨2 * r.1 + 1, by omega⟩ + e_sp ⟨2 * r.1 + 1, by omega⟩ u) % 2 = 1 := by
      dsimp only [e_sp, g_sp]; omega
    rcases hodd with h0 | h1
    · have hz := local_conc_step3.2.1 _ _ _ ⟨(I u).1 ⟨2 * r.1, by omega⟩, rfl⟩
        ⟨w.1 ⟨2 * r.1, by omega⟩, rfl⟩ ⟨F.1 ⟨2 * r.1, by omega⟩, rfl⟩ h0
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1, by omega⟩) (by simp [hz]), zero_mul]
    · have hz := local_conc_step3.2.1 _ _ _ ⟨(I u).1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩
        ⟨w.1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩ ⟨F.1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩ h1
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1 + 1, by omega⟩) (by simp [hz]), zero_mul]

/-! ## Section 3: Part (11a) — Fixed-universe 3-layer `(A_even, A_odd, B)` Frobenius departure `H(s)` -/

private lemma coeff_powExpand_mul {K : Type} [Field K]
    (P : ℕ) (hP : 0 < P) (N : ℕ) (S_A S_B : PowerSeries K) :
    PowerSeries.coeff N (powExpand P hP S_A * S_B) =
    ∑ kA : Fin (N / P + 1), PowerSeries.coeff kA.1 S_A * PowerSeries.coeff (N - P * kA.1) S_B := by
  rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (powExpand P hP S_A) * PowerSeries.coeff b S_B)]
  simp_rw [coeff_powExpand]
  let fMul : Fin (N / P + 1) → ℕ := fun kA => P * kA.1
  have hfMul_inj : Function.Injective fMul := fun x y h => Fin.ext (Nat.eq_of_mul_eq_mul_left hP h)
  have hsub : Finset.univ.image fMul ⊆ Finset.range (N + 1) := by
    intro a ha; obtain ⟨kA, _, rfl⟩ := Finset.mem_image.mp ha
    have hle : kA.1 ≤ N / P := Nat.lt_succ_iff.mp kA.2
    have hmul : P * kA.1 ≤ N := by
      calc P * kA.1 ≤ P * (N / P) := Nat.mul_le_mul_left P hle
        _ ≤ N := Nat.mul_div_le N P
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hmul)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => hfMul_inj h)]
    refine Finset.sum_congr rfl fun kA _ => ?_
    rw [if_pos (dvd_mul_right P kA.1), Nat.mul_div_cancel_left _ hP]
  · intro a ha hnot
    have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hd : P ∣ a
    · exfalso; apply hnot
      obtain ⟨q, rfl⟩ := hd
      have hq_le : q ≤ N / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact ha_le)
      exact Finset.mem_image.mpr ⟨⟨q, Nat.lt_succ_of_le hq_le⟩, Finset.mem_univ _, rfl⟩
    · rw [if_neg hd, zero_mul]

private lemma neg_coeff_mul_powExpand2_mul {K : Type} [Field K]
    (P b : ℕ) (hP : 0 < P) (hb : 0 < b) (M_nat : ℕ) (H_u S_ev S_od S_B : PowerSeries K) :
    - PowerSeries.coeff M_nat (H_u * (powExpand P hP S_ev * powExpand b hb S_od * S_B)) =
    ∑ kEv : Fin (M_nat / P + 1),
      ∑ kOd : Fin (M_nat / b + 1),
        ∑ kB : Fin (M_nat + 1),
          if P * kEv.1 + b * kOd.1 + kB.1 ≤ M_nat then
            (- PowerSeries.coeff (M_nat - (P * kEv.1 + b * kOd.1 + kB.1)) H_u) *
            PowerSeries.coeff kEv.1 S_ev * PowerSeries.coeff kOd.1 S_od * PowerSeries.coeff kB.1 S_B
          else 0 := by
  rw [PowerSeries.coeff_mul, ← Finset.sum_neg_distrib,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d K_tot =>
        -(PowerSeries.coeff d H_u *
          PowerSeries.coeff K_tot (powExpand P hP S_ev * powExpand b hb S_od * S_B)))]
  have hrefl :
      (∑ d ∈ Finset.range (M_nat + 1),
        -(PowerSeries.coeff d H_u *
          PowerSeries.coeff (M_nat - d) (powExpand P hP S_ev * powExpand b hb S_od * S_B))) =
      ∑ K_tot ∈ Finset.range (M_nat + 1),
        (- PowerSeries.coeff (M_nat - K_tot) H_u) *
          PowerSeries.coeff K_tot (powExpand P hP S_ev * (powExpand b hb S_od * S_B)) := by
    rw [← Finset.sum_range_reflect (fun d =>
      -(PowerSeries.coeff d H_u *
        PowerSeries.coeff (M_nat - d) (powExpand P hP S_ev * powExpand b hb S_od * S_B))) (M_nat + 1)]
    refine Finset.sum_congr rfl fun K_tot hK => ?_
    have hK_le : K_tot ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
    have h1 : M_nat + 1 - 1 - K_tot = M_nat - K_tot := by omega
    have h2 : M_nat - (M_nat - K_tot) = K_tot := by omega
    rw [h1, h2, mul_assoc]; ring
  rw [hrefl]
  have hinner : ∀ K_tot ∈ Finset.range (M_nat + 1),
      (- PowerSeries.coeff (M_nat - K_tot) H_u) *
        PowerSeries.coeff K_tot (powExpand P hP S_ev * (powExpand b hb S_od * S_B)) =
      ∑ kEv : Fin (M_nat / P + 1),
        ∑ kOd : Fin (M_nat / b + 1),
          ∑ kB : Fin (M_nat + 1),
            if P * kEv.1 + b * kOd.1 + kB.1 = K_tot then
              (- PowerSeries.coeff (M_nat - K_tot) H_u) *
              PowerSeries.coeff kEv.1 S_ev * PowerSeries.coeff kOd.1 S_od * PowerSeries.coeff kB.1 S_B
            else 0 := by
    intro K_tot hK
    have hK_le : K_tot ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
    rw [coeff_powExpand_mul P hP K_tot S_ev (powExpand b hb S_od * S_B)]
    simp_rw [coeff_powExpand_mul b hb _ S_od S_B]
    have hRHS_collapse :
        (∑ kEv : Fin (M_nat / P + 1),
          ∑ kOd : Fin (M_nat / b + 1),
            ∑ kB : Fin (M_nat + 1),
              if P * kEv.1 + b * kOd.1 + kB.1 = K_tot then
                (- PowerSeries.coeff (M_nat - K_tot) H_u) *
                PowerSeries.coeff kEv.1 S_ev * PowerSeries.coeff kOd.1 S_od * PowerSeries.coeff kB.1 S_B
              else 0) =
        ∑ kEv : Fin (M_nat / P + 1),
          if P * kEv.1 ≤ K_tot then
            ∑ kOd : Fin (M_nat / b + 1),
              if b * kOd.1 ≤ K_tot - P * kEv.1 then
                (- PowerSeries.coeff (M_nat - K_tot) H_u) *
                PowerSeries.coeff kEv.1 S_ev * PowerSeries.coeff kOd.1 S_od *
                  PowerSeries.coeff (K_tot - P * kEv.1 - b * kOd.1) S_B
              else 0
          else 0 := by
      refine Finset.sum_congr rfl fun kEv _ => ?_
      by_cases h1 : P * kEv.1 ≤ K_tot
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun kOd _ => ?_
        by_cases h2 : b * kOd.1 ≤ K_tot - P * kEv.1
        · rw [if_pos h2, Finset.sum_eq_single (⟨K_tot - P * kEv.1 - b * kOd.1, by omega⟩ : Fin (M_nat + 1))]
          · rw [if_pos (by dsimp; omega)]
          · intro kB _ hne; rw [if_neg (fun h => hne (Fin.ext (by dsimp; omega)))]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [if_neg h2]; exact Finset.sum_eq_zero fun kB _ => if_neg (by omega)
      · rw [if_neg h1]
        exact Finset.sum_eq_zero fun kOd _ => Finset.sum_eq_zero fun kB _ => if_neg (by omega)
    rw [hRHS_collapse, Finset.mul_sum]
    -- Reindex `Fin (K_tot / P + 1)` into `Fin (M_nat / P + 1)`
    have hdivP : K_tot / P ≤ M_nat / P := Nat.div_le_div_right hK_le
    let embEv : Fin (K_tot / P + 1) ↪ Fin (M_nat / P + 1) :=
      ⟨fun x => ⟨x.1, by have := x.2; omega⟩, fun a c h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embEv))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun kEv _ => ?_
      have hEv_le : P * kEv.1 ≤ K_tot := by
        have hk : kEv.1 ≤ K_tot / P := Nat.lt_succ_iff.mp kEv.2
        calc P * kEv.1 ≤ P * (K_tot / P) := Nat.mul_le_mul_left P hk
          _ ≤ K_tot := Nat.mul_div_le K_tot P
      have hEv_val : (embEv kEv).1 = kEv.1 := rfl
      simp only [hEv_val]
      rw [if_pos hEv_le, Finset.mul_sum, Finset.mul_sum]
      have hdivb : (K_tot - P * kEv.1) / b ≤ M_nat / b := Nat.div_le_div_right (by omega)
      let embOd : Fin ((K_tot - P * kEv.1) / b + 1) ↪ Fin (M_nat / b + 1) :=
        ⟨fun x => ⟨x.1, by have := x.2; omega⟩, fun a c h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embOd))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun kOd _ => ?_
        have hOd_le : b * kOd.1 ≤ K_tot - P * kEv.1 := by
          have hk : kOd.1 ≤ (K_tot - P * kEv.1) / b := Nat.lt_succ_iff.mp kOd.2
          calc b * kOd.1 ≤ b * ((K_tot - P * kEv.1) / b) := Nat.mul_le_mul_left b hk
            _ ≤ K_tot - P * kEv.1 := Nat.mul_div_le _ b
        have hOd_val : (embOd kOd).1 = kOd.1 := rfl
        simp only [hOd_val]
        rw [if_pos hOd_le]; ring
      · intro kOd _ hnot
        have hgt : ¬ b * kOd.1 ≤ K_tot - P * kEv.1 := by
          intro hle; apply hnot
          have hk : kOd.1 ≤ (K_tot - P * kEv.1) / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hle)
          exact Finset.mem_map.mpr ⟨⟨kOd.1, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [if_neg hgt]
    · intro kEv _ hnot
      have hgt : ¬ P * kEv.1 ≤ K_tot := by
        intro hle; apply hnot
        have hk : kEv.1 ≤ K_tot / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hle)
        exact Finset.mem_map.mpr ⟨⟨kEv.1, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [if_neg hgt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun kEv _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kOd _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kB _ => ?_
  by_cases hle : P * kEv.1 + b * kOd.1 + kB.1 ≤ M_nat
  · rw [if_pos hle, Finset.sum_eq_single (P * kEv.1 + b * kOd.1 + kB.1)]
    · rw [if_pos rfl]
    · intro K_tot _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  · rw [if_neg hle]
    exact Finset.sum_eq_zero fun K_tot hK => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
      rw [if_neg (by omega)]

private lemma twin_sum_zero_of_bad {K : Type} [Field K] {m R' : ℕ}
    (t : Fin m → K) (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow (2 * R') (E u))
    (w : StrictPartPow (2 * R') M) (u : Fin m) (E' : ℕ)
    (hbad : E' < (∑ sp : Fin (2 * R'), ((∑ i ∈ (I u).1 sp, (2 * i + 1)) +
        (∑ i ∈ w.1 sp, (2 * i + 1))) % 2) ∨
      E' % 2 ≠ (∑ sp : Fin (2 * R'), ((∑ i ∈ (I u).1 sp, (2 * i + 1)) +
        (∑ i ∈ w.1 sp, (2 * i + 1))) % 2) % 2) :
    (∑ F : StrictPartPow (2 * R') E',
      if ∀ r : Fin R',
          (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
        (∏ sp : Fin (2 * R'),
          (Classical.choose cauchy_cluster_fusion
            (∑ i ∈ F.1 sp, (2 * i + 1)) (∑ i ∈ w.1 sp, (2 * i + 1))
            (∑ i ∈ (I u).1 sp, (2 * i + 1))
            ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin (2 * R'),
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1)
                else ∑ i ∈ (I v).1 sp, (2 * i + 1))
              (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                else ⟨(I v).1 sp, by simp [hv]⟩)))
      else 0) = 0 := by
  refine Finset.sum_eq_zero fun F _ => ?_
  split_ifs
  · have hex : ∃ sp : Fin (2 * R'),
        ((∑ i ∈ F.1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1)) +
         (∑ i ∈ (I u).1 sp, (2 * i + 1))) % 2 = 1 := by
      by_contra hall; push Not at hall
      have hpar : ∀ sp : Fin (2 * R'),
          (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 =
          ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2 := fun sp => by
        have := hall sp; omega
      rcases hbad with hlt | hne
      · have hle : ∀ sp : Fin (2 * R'),
            ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2 ≤
              ∑ i ∈ F.1 sp, (2 * i + 1) := fun sp => by
          have := hpar sp; omega
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun sp _ => hle sp
        rw [F.2] at hsum_le; omega
      · have hmod := sum_mod2_eq Finset.univ (fun sp => ∑ i ∈ F.1 sp, (2 * i + 1))
          (fun sp => ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2)
          (fun sp _ => by rw [hpar sp, Nat.mod_mod])
        rw [F.2] at hmod; exact hne hmod
    obtain ⟨sp, hsp⟩ := hex
    have hz := local_conc_step3.2.1 _ _ _ ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ hsp
    rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by simp [hz]), zero_mul]
  · rfl

private lemma part11a_reindex_u {K : Type} [Field K]
    (P b : ℕ) (hP : 0 < P) (hb : 0 < b) (m : ℕ) (ζP ζb ζ : Fin m → K)
    (R R' : ℕ) (E_ev E_od E_B : Fin m → ℕ) (M_ev M_od M_B : ℕ)
    (I_ev : ∀ u : Fin m, StrictPartPow R (E_ev u)) (w_ev : StrictPartPow R M_ev)
    (I_od : ∀ u : Fin m, StrictPartPow R (E_od u)) (w_od : StrictPartPow R M_od)
    (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u)) (w_B : StrictPartPow (2 * R') M_B)
    (u : Fin m) (J_max_u : ℤ) (H_u S_ev S_od S_B : PowerSeries K)
    (π_ev_u δ_ev_u π_od_u δ_od_u π_B_u δ_B_u M_nat : ℕ)
    (hδev_def : δ_ev_u = ∑ sp : Fin R,
      ((∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) + (∑ i ∈ w_ev.1 sp, (2 * i + 1))) % 2)
    (hδod_def : δ_od_u = ∑ sp : Fin R,
      ((∑ i ∈ (I_od u).1 sp, (2 * i + 1)) + (∑ i ∈ w_od.1 sp, (2 * i + 1))) % 2)
    (hδB_def : δ_B_u = ∑ sp' : Fin (2 * R'),
      ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2)
    (hPev : 2 * π_ev_u + δ_ev_u = E_ev u + M_ev)
    (hPod : 2 * π_od_u + δ_od_u = E_od u + M_od)
    (hPB : 2 * π_B_u + δ_B_u = E_B u + M_B)
    (hM_eq : (M_nat : ℤ) = (P * π_ev_u + b * π_od_u + π_B_u : ℤ) + J_max_u)
    (signEv signOd : K)
    (hSev : ∀ k : ℕ, PowerSeries.coeff k S_ev = signEv *
      ∑ F : StrictPartPow R (2 * k + δ_ev_u),
        (∏ sp : Fin R,
          (Classical.choose cauchy_cluster_fusion (∑ i ∈ F.1 sp, (2 * i + 1))
            (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
            ⟨(I_ev u).1 sp, rfl⟩ ⟨w_ev.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry ζP)
            (cauchyVerts
              (m := fun w => if w = u then ∑ i ∈ F.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
              (fun w => if hw : w = u then ⟨F.1 sp, by simp [hw]⟩
                else ⟨(I_ev w).1 sp, by simp [hw]⟩))))
    (hSod : ∀ k : ℕ, PowerSeries.coeff k S_od = signOd *
      ∑ F : StrictPartPow R (2 * k + δ_od_u),
        (∏ sp : Fin R,
          (Classical.choose cauchy_cluster_fusion (∑ i ∈ F.1 sp, (2 * i + 1))
            (∑ i ∈ w_od.1 sp, (2 * i + 1)) (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
            ⟨(I_od u).1 sp, rfl⟩ ⟨w_od.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry ζb)
            (cauchyVerts
              (m := fun w => if w = u then ∑ i ∈ F.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
              (fun w => if hw : w = u then ⟨F.1 sp, by simp [hw]⟩
                else ⟨(I_od w).1 sp, by simp [hw]⟩))))
    (hSB : ∀ k : ℕ, PowerSeries.coeff k S_B =
      ∑ F : StrictPartPow (2 * R') (2 * k + δ_B_u),
        if ∀ r : Fin R',
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (Classical.choose cauchy_cluster_fusion (∑ i ∈ F.1 sp', (2 * i + 1))
              (∑ i ∈ w_B.1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
              ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = u then ∑ i ∈ F.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => if hw : w = u then ⟨F.1 sp', by simp [hw]⟩
                  else ⟨(I_B w).1 sp', by simp [hw]⟩)))
        else 0) :
    let B_cap : ℕ := Int.toNat
      ((P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u)
    signEv * signOd *
    (∑ E'_ev : Fin (B_cap / P + 1),
      ∑ E'_od : Fin (B_cap / b + 1),
        ∑ E'_B : Fin (B_cap + 1),
          if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
             E'_ev.1 % 2 = (E_ev u + M_ev) % 2 ∧
             E'_od.1 % 2 = (E_od u + M_od) % 2 ∧
             E'_B.1 % 2 = (E_B u + M_B) % 2 then
            (- PowerSeries.coeff (Int.toNat (J_max_u -
              (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ)) / 2))) H_u) *
            (∑ F_ev : StrictPartPow R E'_ev.1,
              (∏ sp : Fin R,
                (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                  (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
                  ⟨(I_ev u).1 sp, rfl⟩ ⟨w_ev.1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R,
                pfaffianList (cauchyPairEntry ζP)
                  (cauchyVerts
                    (m := fun w => if w = u then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩
                      else ⟨(I_ev w).1 sp, by simp [hw]⟩)))) *
            (∑ F_od : StrictPartPow R E'_od.1,
              (∏ sp : Fin R,
                (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_od.1 sp, (2 * i + 1))
                  (∑ i ∈ w_od.1 sp, (2 * i + 1)) (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
                  ⟨(I_od u).1 sp, rfl⟩ ⟨w_od.1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R,
                pfaffianList (cauchyPairEntry ζb)
                  (cauchyVerts
                    (m := fun w => if w = u then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩
                      else ⟨(I_od w).1 sp, by simp [hw]⟩)))) *
            (∑ F_B : StrictPartPow (2 * R') E'_B.1,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ w_B.1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                    ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))
              else 0)
          else 0) =
    - PowerSeries.coeff M_nat (H_u * (powExpand P hP S_ev * powExpand b hb S_od * S_B)) := by
  intro B_cap
  rw [neg_coeff_mul_powExpand2_mul P b hP hb M_nat H_u S_ev S_od S_B]
  have hE_nat : (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u =
      2 * (M_nat : ℤ) + (P * δ_ev_u + b * δ_od_u + δ_B_u : ℤ) := by
    have h1 : (E_ev u + M_ev : ℤ) = 2 * (π_ev_u : ℤ) + (δ_ev_u : ℤ) := by exact_mod_cast hPev.symm
    have h2 : (E_od u + M_od : ℤ) = 2 * (π_od_u : ℤ) + (δ_od_u : ℤ) := by exact_mod_cast hPod.symm
    have h3 : (E_B u + M_B : ℤ) = 2 * (π_B_u : ℤ) + (δ_B_u : ℤ) := by exact_mod_cast hPB.symm
    have hs : (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) =
        (P : ℤ) * (E_ev u + M_ev : ℤ) + (b : ℤ) * (E_od u + M_od : ℤ) + (E_B u + M_B : ℤ) := by ring
    rw [hs, h1, h2, h3, hM_eq]; ring
  have hBcap : B_cap = 2 * M_nat + (P * δ_ev_u + b * δ_od_u + δ_B_u) := by
    have : (B_cap : ℤ) = (2 * M_nat + (P * δ_ev_u + b * δ_od_u + δ_B_u) : ℕ) := by
      dsimp only [B_cap]; rw [hE_nat, Int.toNat_of_nonneg (by positivity)]; push_cast; ring
    exact_mod_cast this
  have hEv_lt : ∀ kEv : Fin (M_nat / P + 1), 2 * kEv.1 + δ_ev_u < B_cap / P + 1 := fun kEv => by
    have hk : kEv.1 ≤ M_nat / P := Nat.lt_succ_iff.mp kEv.2
    have hmul : P * (2 * kEv.1 + δ_ev_u) ≤ B_cap := by
      have h1 : P * kEv.1 ≤ M_nat := (Nat.mul_le_mul_left P hk).trans (Nat.mul_div_le M_nat P)
      rw [hBcap]; nlinarith
    have hdiv : 2 * kEv.1 + δ_ev_u ≤ B_cap / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hmul)
    omega
  have hOd_lt : ∀ kOd : Fin (M_nat / b + 1), 2 * kOd.1 + δ_od_u < B_cap / b + 1 := fun kOd => by
    have hk : kOd.1 ≤ M_nat / b := Nat.lt_succ_iff.mp kOd.2
    have hmul : b * (2 * kOd.1 + δ_od_u) ≤ B_cap := by
      have h1 : b * kOd.1 ≤ M_nat := (Nat.mul_le_mul_left b hk).trans (Nat.mul_div_le M_nat b)
      rw [hBcap]; nlinarith
    have hdiv : 2 * kOd.1 + δ_od_u ≤ B_cap / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hmul)
    omega
  have hB_lt : ∀ kB : Fin (M_nat + 1), 2 * kB.1 + δ_B_u < B_cap + 1 := fun kB => by
    have := kB.2; rw [hBcap]; omega
  let embEv : Fin (M_nat / P + 1) ↪ Fin (B_cap / P + 1) :=
    ⟨fun kEv => ⟨2 * kEv.1 + δ_ev_u, hEv_lt kEv⟩, fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embOd : Fin (M_nat / b + 1) ↪ Fin (B_cap / b + 1) :=
    ⟨fun kOd => ⟨2 * kOd.1 + δ_od_u, hOd_lt kOd⟩, fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embB : Fin (M_nat + 1) ↪ Fin (B_cap + 1) :=
    ⟨fun kB => ⟨2 * kB.1 + δ_B_u, hB_lt kB⟩, fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hEv_val : ∀ kEv, (embEv kEv).1 = 2 * kEv.1 + δ_ev_u := fun _ => rfl
  have hOd_val : ∀ kOd, (embOd kOd).1 = 2 * kOd.1 + δ_od_u := fun _ => rfl
  have hB_val : ∀ kB, (embB kB).1 = 2 * kB.1 + δ_B_u := fun _ => rfl
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embEv))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun kEv _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embOd))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun kOd _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embB))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun kB _ => ?_
        have hlin : (P * (embEv kEv).1 + b * (embOd kOd).1 + (embB kB).1 : ℤ) =
            2 * (P * kEv.1 + b * kOd.1 + kB.1 : ℤ) + (P * δ_ev_u + b * δ_od_u + δ_B_u : ℤ) := by
          rw [hEv_val, hOd_val, hB_val]; push_cast; ring
        have hcond_iff :
            ((P * (embEv kEv).1 + b * (embOd kOd).1 + (embB kB).1 : ℤ) ≤
                (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
             (embEv kEv).1 % 2 = (E_ev u + M_ev) % 2 ∧
             (embOd kOd).1 % 2 = (E_od u + M_od) % 2 ∧
             (embB kB).1 % 2 = (E_B u + M_B) % 2) ↔
            P * kEv.1 + b * kOd.1 + kB.1 ≤ M_nat := by
          constructor
          · intro h; have hle := h.1; rw [hlin, hE_nat] at hle; omega
          · intro hle
            refine ⟨by rw [hlin, hE_nat]; omega, ?_, ?_, ?_⟩
            · rw [hEv_val]; omega
            · rw [hOd_val]; omega
            · rw [hB_val]; omega
        rw [mul_ite, mul_zero]
        by_cases hle : P * kEv.1 + b * kOd.1 + kB.1 ≤ M_nat
        · rw [if_pos (hcond_iff.mpr hle), if_pos hle]
          have hJ_idx : Int.toNat (J_max_u - (((P * (embEv kEv).1 + b * (embOd kOd).1 + (embB kB).1 : ℤ) -
              (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ)) / 2)) =
              M_nat - (P * kEv.1 + b * kOd.1 + kB.1) := by
            have hdiff : (P * (embEv kEv).1 + b * (embOd kOd).1 + (embB kB).1 : ℤ) -
                (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) =
                2 * ((P * kEv.1 + b * kOd.1 + kB.1 : ℤ) - (P * π_ev_u + b * π_od_u + π_B_u : ℤ)) := by
              have h1 : (E_ev u + M_ev : ℤ) = 2 * (π_ev_u : ℤ) + (δ_ev_u : ℤ) := by exact_mod_cast hPev.symm
              have h2 : (E_od u + M_od : ℤ) = 2 * (π_od_u : ℤ) + (δ_od_u : ℤ) := by exact_mod_cast hPod.symm
              have h3 : (E_B u + M_B : ℤ) = 2 * (π_B_u : ℤ) + (δ_B_u : ℤ) := by exact_mod_cast hPB.symm
              have hs : (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) =
                  (P : ℤ) * (E_ev u + M_ev : ℤ) + (b : ℤ) * (E_od u + M_od : ℤ) + (E_B u + M_B : ℤ) := by ring
              rw [hlin, hs, h1, h2, h3]; ring
            rw [hdiff, Int.mul_ediv_cancel_left _ (by norm_num)]
            have hsub : J_max_u - ((P * kEv.1 + b * kOd.1 + kB.1 : ℤ) - (P * π_ev_u + b * π_od_u + π_B_u : ℤ)) =
                ((M_nat - (P * kEv.1 + b * kOd.1 + kB.1) : ℕ) : ℤ) := by omega
            rw [hsub]; exact Int.toNat_natCast _
          rw [hJ_idx, hSev kEv.1, hSod kOd.1, hSB kB.1]
          exact (fun a b c d e f : K => by ring : ∀ a b c d e f : K, a * b * ((c * d) * e * f) = c * (a * d) * (b * e) * f) _ _ _ _ _ _
        · rw [if_neg (mt hcond_iff.mp hle), if_neg hle]
      · intro E'_B _ hnot
        rw [mul_ite, mul_zero]
        by_cases hcond :
            ((P * (embEv kEv).1 + b * (embOd kOd).1 + E'_B.1 : ℤ) ≤
                (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
             (embEv kEv).1 % 2 = (E_ev u + M_ev) % 2 ∧
             (embOd kOd).1 % 2 = (E_od u + M_od) % 2 ∧
             E'_B.1 % 2 = (E_B u + M_B) % 2)
        · rw [if_pos hcond]
          have hbad : E'_B.1 < δ_B_u ∨ E'_B.1 % 2 ≠ δ_B_u % 2 := by
            by_contra hok; push Not at hok
            have hEv_ge : P * δ_ev_u ≤ P * (embEv kEv).1 := Nat.mul_le_mul_left P (by rw [hEv_val]; omega)
            have hOd_ge : b * δ_od_u ≤ b * (embOd kOd).1 := Nat.mul_le_mul_left b (by rw [hOd_val]; omega)
            have hle := le_trans hcond.1 (le_of_eq hE_nat)
            have hlt' : (E'_B.1 - δ_B_u) / 2 < M_nat + 1 := by omega
            apply hnot
            exact Finset.mem_map.mpr ⟨⟨(E'_B.1 - δ_B_u) / 2, hlt'⟩, Finset.mem_univ _, Fin.ext (by rw [hB_val]; dsimp only; omega)⟩
          rw [hδB_def] at hbad
          rw [twin_sum_zero_of_bad ζ E_B M_B I_B w_B u E'_B.1 hbad, mul_zero, mul_zero]
        · rw [if_neg hcond]
    · intro E'_od _ hnot
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun E'_B _ => ?_
      rw [mul_ite, mul_zero]
      by_cases hcond :
          ((P * (embEv kEv).1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
              (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
           (embEv kEv).1 % 2 = (E_ev u + M_ev) % 2 ∧
           E'_od.1 % 2 = (E_od u + M_od) % 2 ∧
           E'_B.1 % 2 = (E_B u + M_B) % 2)
      · rw [if_pos hcond]
        have hbad : (E'_od.1 < δ_od_u ∨ E'_od.1 % 2 ≠ δ_od_u % 2) ∨ (E'_B.1 < δ_B_u) := by
          by_contra hok; push Not at hok
          have hEv_ge : P * δ_ev_u ≤ P * (embEv kEv).1 := Nat.mul_le_mul_left P (by rw [hEv_val]; omega)
          have hle := le_trans hcond.1 (le_of_eq hE_nat)
          have hb_le : b * ((E'_od.1 - δ_od_u) / 2) ≤ M_nat := by
            have h1 : 2 * ((E'_od.1 - δ_od_u) / 2) + δ_od_u = E'_od.1 := by omega
            have h2 : b * E'_od.1 = 2 * (b * ((E'_od.1 - δ_od_u) / 2)) + b * δ_od_u := by
              calc b * E'_od.1 = b * (2 * ((E'_od.1 - δ_od_u) / 2) + δ_od_u) := congrArg (b * ·) h1.symm
                _ = 2 * (b * ((E'_od.1 - δ_od_u) / 2)) + b * δ_od_u := by ring
            omega
          have hlt' : (E'_od.1 - δ_od_u) / 2 < M_nat / b + 1 :=
            Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hb_le))
          apply hnot
          exact Finset.mem_map.mpr ⟨⟨(E'_od.1 - δ_od_u) / 2, hlt'⟩, Finset.mem_univ _, Fin.ext (by rw [hOd_val]; dsimp only; omega)⟩
        rcases hbad with hOd | hB
        · rw [hδod_def] at hOd
          rw [single_species_sum_zero_of_bad ζb E_od M_od I_od w_od u E'_od.1 hOd, mul_zero, zero_mul, mul_zero]
        · rw [hδB_def] at hB
          rw [twin_sum_zero_of_bad ζ E_B M_B I_B w_B u E'_B.1 (Or.inl hB), mul_zero, mul_zero]
      · rw [if_neg hcond]
  · intro E'_ev _ hnot
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun E'_od _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun E'_B _ => ?_
    rw [mul_ite, mul_zero]
    by_cases hcond :
        ((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
            (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
         E'_ev.1 % 2 = (E_ev u + M_ev) % 2 ∧
         E'_od.1 % 2 = (E_od u + M_od) % 2 ∧
         E'_B.1 % 2 = (E_B u + M_B) % 2)
    · rw [if_pos hcond]
      have hbad : (E'_ev.1 < δ_ev_u ∨ E'_ev.1 % 2 ≠ δ_ev_u % 2) ∨ E'_od.1 < δ_od_u ∨ E'_B.1 < δ_B_u := by
        by_contra hok; push Not at hok
        have hle := le_trans hcond.1 (le_of_eq hE_nat)
        have hOd_ge : b * δ_od_u ≤ b * E'_od.1 := Nat.mul_le_mul_left b hok.2.1
        have hP_le : P * ((E'_ev.1 - δ_ev_u) / 2) ≤ M_nat := by
          have h1 : 2 * ((E'_ev.1 - δ_ev_u) / 2) + δ_ev_u = E'_ev.1 := by omega
          have h2 : P * E'_ev.1 = 2 * (P * ((E'_ev.1 - δ_ev_u) / 2)) + P * δ_ev_u := by
            calc P * E'_ev.1 = P * (2 * ((E'_ev.1 - δ_ev_u) / 2) + δ_ev_u) := congrArg (P * ·) h1.symm
              _ = 2 * (P * ((E'_ev.1 - δ_ev_u) / 2)) + P * δ_ev_u := by ring
          omega
        have hlt' : (E'_ev.1 - δ_ev_u) / 2 < M_nat / P + 1 :=
          Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hP_le))
        apply hnot
        exact Finset.mem_map.mpr ⟨⟨(E'_ev.1 - δ_ev_u) / 2, hlt'⟩, Finset.mem_univ _, Fin.ext (by rw [hEv_val]; dsimp only; omega)⟩
      rcases hbad with hEv | hOd | hB
      · rw [hδev_def] at hEv
        rw [single_species_sum_zero_of_bad ζP E_ev M_ev I_ev w_ev u E'_ev.1 hEv, mul_zero, zero_mul, zero_mul, mul_zero]
      · rw [hδod_def] at hOd
        rw [single_species_sum_zero_of_bad ζb E_od M_od I_od w_od u E'_od.1 (Or.inl hOd), mul_zero, zero_mul, mul_zero]
      · rw [hδB_def] at hB
        rw [twin_sum_zero_of_bad ζ E_B M_B I_B w_B u E'_B.1 (Or.inl hB), mul_zero, mul_zero]
    · rw [if_neg hcond]

private lemma part11a_direct_move_m (p : ℕ) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (e_P e_b m : ℕ) (ζ : Fin m → K) (hζ : Function.Injective ζ)
    (ζ_v : K) (hζv : ∀ u : Fin m, ζ u ≠ ζ_v)
    (o_c : Fin m) (seams : Finset (Fin m)) (ho : o_c ∉ seams)
    (L_cut : ℕ) (hL : 1 ≤ L_cut) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let P : ℕ := p ^ e_P
    let b : ℕ := p ^ e_b
    let J_max : Fin m → ℤ := fun u =>
      if u = o_c then (seams.card * (L_cut - 1) : ℤ)
      else if u ∈ seams then -(L_cut : ℤ) else -1
    ∃ w_res : Fin m → ℤ → K,
      ∀ (R R' : ℕ) (E_ev E_od E_B : Fin m → ℕ) (M_ev M_od M_B : ℕ)
        (I_ev : ∀ u : Fin m, StrictPartPow R (E_ev u)) (w_ev : StrictPartPow R M_ev)
        (I_od : ∀ u : Fin m, StrictPartPow R (E_od u)) (w_od : StrictPartPow R M_od)
        (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u)) (w_B : StrictPartPow (2 * R') M_B),
        (∀ (u : Fin m) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
            (cauchyVerts
              (m := fun w => Fin.lastCases (∑ i ∈ w_ev.1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w)
              (fun w => Fin.lastCases
                (motive := fun w => StrictPart (Fin.lastCases
                  (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w))
                ⟨w_ev.1 sp, by simp⟩ (fun u => ⟨(I_ev u).1 sp, by simp⟩) w))) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ b) (ζ_v ^ b)))
            (cauchyVerts
              (m := fun w => Fin.lastCases (∑ i ∈ w_od.1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w)
              (fun w => Fin.lastCases
                (motive := fun w => StrictPart (Fin.lastCases
                  (∑ i ∈ w_od.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w))
                ⟨w_od.1 sp, by simp⟩ (fun u => ⟨(I_od u).1 sp, by simp⟩) w))) *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
            (cauchyVerts
              (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
                (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
              (fun w => Fin.lastCases
                (motive := fun w => StrictPart (Fin.lastCases
                  (∑ i ∈ w_B.1 sp', (2 * i + 1)) (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
                ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) =
        ∑ u : Fin m,
          let signU : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin m => u.1 < w.1),
            (((∑ i ∈ w_ev.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2) +
             ((∑ i ∈ w_od.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2)))
          let B_cap : ℕ := Int.toNat
            ((P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max u)
          signU *
          ∑ E'_ev : Fin (B_cap / P + 1),
            ∑ E'_od : Fin (B_cap / b + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                      (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max u ∧
                   E'_ev.1 % 2 = (E_ev u + M_ev) % 2 ∧
                   E'_od.1 % 2 = (E_od u + M_od) % 2 ∧
                   E'_B.1 % 2 = (E_B u + M_B) % 2 then
                  w_res u (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                    (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ)) / 2) *
                  (∑ F_ev : StrictPartPow R E'_ev.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                        (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
                        ⟨(I_ev u).1 sp, rfl⟩ ⟨w_ev.1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩
                            else ⟨(I_ev w).1 sp, by simp [hw]⟩)))) *
                  (∑ F_od : StrictPartPow R E'_od.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                        (∑ i ∈ w_od.1 sp, (2 * i + 1)) (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
                        ⟨(I_od u).1 sp, rfl⟩ ⟨w_od.1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩
                            else ⟨(I_od w).1 sp, by simp [hw]⟩)))) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ w_B.1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                    else 0)
                else 0 := by
  intro twoPt P b J_max
  have hP : 0 < P := pow_pos (Fact.out : Nat.Prime p).pos e_P
  have hb : 0 < b := pow_pos (Fact.out : Nat.Prime p).pos e_b
  have : CharP K p := charP_of_algebra_zmod p K
  let N_o : ℕ := seams.card * (L_cut - 1) + 1
  let numH : Polynomial K := ∏ s ∈ seams, (Polynomial.X - Polynomial.C (ζ s)) ^ (L_cut - 1)
  have hnumH_deg : numH.natDegree = seams.card * (L_cut - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C (ζ s)).pow _]
    calc ∑ s ∈ seams, ((Polynomial.X - Polynomial.C (ζ s) : Polynomial K) ^ (L_cut - 1)).natDegree
        = ∑ _s ∈ seams, (L_cut - 1) := Finset.sum_congr rfl fun s _ => by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = seams.card * (L_cut - 1) := by simp
  have hnumH_ev_ne : numH.eval ζ_v ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (hζv s).symm)
  have hden_oc_ne : (ζ_v - ζ o_c) ^ N_o ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hζv o_c).symm)
  let c_H : K := numH.eval ζ_v / (ζ_v - ζ o_c) ^ N_o
  let denH_u : Fin m → Polynomial K := fun u =>
    if u = o_c then (Polynomial.X + Polynomial.C (ζ u - ζ_v))
    else (Polynomial.X + Polynomial.C (ζ u - ζ_v)) * (Polynomial.X + Polynomial.C (ζ u - ζ o_c)) ^ N_o
  have hdenH_ne0 : ∀ u : Fin m, (denH_u u).eval 0 ≠ 0 := fun u => by
    dsimp only [denH_u]; split_ifs with hoc
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact sub_ne_zero.mpr (hζv u)
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (hζv u)) (pow_ne_zero _ (sub_ne_zero.mpr fun h => hoc (hζ h)))
  choose invDenH hinvDenH using fun u => powerSeries_unit_inv (denH_u u) (hdenH_ne0 u)
  let numH_loc : Fin m → Polynomial K := fun u =>
    if u ∈ seams then ∏ s ∈ seams.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ s)) ^ (L_cut - 1)
    else numH.comp (Polynomial.X + Polynomial.C (ζ u))
  have hnumH_comp : ∀ u : Fin m,
      numH.comp (Polynomial.X + Polynomial.C (ζ u)) =
        (if u ∈ seams then Polynomial.X ^ (L_cut - 1) else 1) * numH_loc u := fun u => by
    dsimp only [numH_loc]; by_cases hus : u ∈ seams
    · rw [if_pos hus, if_pos hus]; dsimp only [numH]
      rw [Polynomial.prod_comp, ← Finset.mul_prod_erase _ _ hus]; congr 1
      · rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        congr 1; ring
    · rw [if_neg hus, if_neg hus, one_mul]
  let H_loc : Fin m → PowerSeries K := fun u => PowerSeries.C c_H⁻¹ * (numH_loc u : PowerSeries K) * invDenH u
  let w_res : Fin m → ℤ → K := fun u J => - PowerSeries.coeff (Int.toNat (J_max u - J)) (H_loc u)
  refine ⟨w_res, ?_⟩
  intro R R' E_ev E_od E_B M_ev M_od M_B I_ev w_ev I_od w_od I_B w_B hIB_tw hwB_tw
  let ζP : Fin m → K := fun u => (ζ u) ^ P
  let ζb : Fin m → K := fun u => (ζ u) ^ b
  have hζP : Function.Injective ζP := by
    have hcomp : ζP = frobPowHom K p e_P ∘ ζ := funext fun u => (frobPowHom_apply p e_P (ζ u)).symm
    rw [hcomp]; exact (frobPowHom K p e_P).injective.comp hζ
  have hζb : Function.Injective ζb := by
    have hcomp : ζb = frobPowHom K p e_b ∘ ζ := funext fun u => (frobPowHom_apply p e_b (ζ u)).symm
    rw [hcomp]; exact (frobPowHom K p e_b).injective.comp hζ
  obtain ⟨P_ev, hPev_deg, hPev_par, hPev_ev, hPev_coeff⟩ :=
    single_species_product_laurent_at ζP hζP E_ev M_ev I_ev w_ev
  obtain ⟨P_od, hPod_deg, hPod_par, hPod_ev, hPod_coeff⟩ :=
    single_species_product_laurent_at ζb hζb E_od M_od I_od w_od
  obtain ⟨P_B, hPB_deg, hPB_par, hPB_ev, hPB_coeff⟩ :=
    twin_paired_product_laurent_from_single ζ hζ E_B M_B I_B w_B hIB_tw hwB_tw
  let π_ev : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) + (∑ i ∈ w_ev.1 sp, (2 * i + 1))) / 2
  let δ_ev : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) + (∑ i ∈ w_ev.1 sp, (2 * i + 1))) % 2
  let π_od : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_od u).1 sp, (2 * i + 1)) + (∑ i ∈ w_od.1 sp, (2 * i + 1))) / 2
  let δ_od : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_od u).1 sp, (2 * i + 1)) + (∑ i ∈ w_od.1 sp, (2 * i + 1))) % 2
  let π_B : Fin m → ℕ := fun u => ∑ sp' : Fin (2 * R'), ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) / 2
  let δ_B : Fin m → ℕ := fun u => ∑ sp' : Fin (2 * R'), ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2
  let a_pts : Fin (m + 1) → K := Fin.snoc ζ ζ_v
  have ha_inj : Function.Injective a_pts := by
    intro x y hxy
    cases x using Fin.lastCases with
    | last => cases y using Fin.lastCases with
      | last => rfl
      | cast u => simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc] at hxy; exact (hζv u hxy.symm).elim
    | cast u => cases y using Fin.lastCases with
      | last => simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc] at hxy; exact (hζv u hxy).elim
      | cast v => simp only [a_pts, Fin.snoc_castSucc] at hxy; rw [hζ hxy]
  let π_all : Fin (m + 1) → ℕ :=
    Fin.lastCases 1 (fun u => P * π_ev u + b * π_od u + π_B u + if u = o_c then N_o else 0)
  let P_tot : Polynomial K :=
    Polynomial.C c_H⁻¹ * numH * P_ev.comp (Polynomial.X ^ P) * P_od.comp (Polynomial.X ^ b) * P_B
  have hπ_sum : ∑ i : Fin (m + 1), π_all i =
      1 + N_o + P * (∑ u : Fin m, π_ev u) + b * (∑ u : Fin m, π_od u) + ∑ u : Fin m, π_B u := by
    rw [Fin.sum_univ_castSucc]
    simp only [π_all, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoc_sum : ∑ u : Fin m, (if u = o_c then N_o else 0) = N_o := by simp
    rw [hoc_sum]; ring
  have hPtot_deg : P_tot = 0 ∨ P_tot.natDegree + 2 ≤ ∑ i : Fin (m + 1), π_all i := by
    by_cases h0 : P_tot = 0
    · exact Or.inl h0
    · right
      have hPev_ne : P_ev ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have hPod_ne : P_od ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have hPB_ne : P_B ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have h1 : P_ev.natDegree ≤ ∑ u : Fin m, π_ev u := hPev_deg.resolve_left hPev_ne
      have h2 : P_od.natDegree ≤ ∑ u : Fin m, π_od u := hPod_deg.resolve_left hPod_ne
      have h3 : P_B.natDegree ≤ ∑ u : Fin m, π_B u := hPB_deg.resolve_left hPB_ne
      have hcP : (P_ev.comp (Polynomial.X ^ P)).natDegree ≤ P * ∑ u : Fin m, π_ev u := by
        have := Polynomial.natDegree_comp_le (p := P_ev) (q := Polynomial.X ^ P)
        rw [Polynomial.natDegree_X_pow] at this
        calc _ ≤ P_ev.natDegree * P := this
          _ = P * P_ev.natDegree := mul_comm _ _
          _ ≤ P * ∑ u : Fin m, π_ev u := Nat.mul_le_mul_left P h1
      have hcb : (P_od.comp (Polynomial.X ^ b)).natDegree ≤ b * ∑ u : Fin m, π_od u := by
        have := Polynomial.natDegree_comp_le (p := P_od) (q := Polynomial.X ^ b)
        rw [Polynomial.natDegree_X_pow] at this
        calc _ ≤ P_od.natDegree * b := this
          _ = b * P_od.natDegree := mul_comm _ _
          _ ≤ b * ∑ u : Fin m, π_od u := Nat.mul_le_mul_left b h2
      have hm1 := Polynomial.natDegree_mul_le (p := Polynomial.C c_H⁻¹ * numH * P_ev.comp (Polynomial.X ^ P) * P_od.comp (Polynomial.X ^ b)) (q := P_B)
      have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C c_H⁻¹ * numH * P_ev.comp (Polynomial.X ^ P)) (q := P_od.comp (Polynomial.X ^ b))
      have hm3 := Polynomial.natDegree_mul_le (p := Polynomial.C c_H⁻¹ * numH) (q := P_ev.comp (Polynomial.X ^ P))
      have hm4 := Polynomial.natDegree_C_mul_le c_H⁻¹ numH
      rw [hnumH_deg] at hm4
      dsimp only [P_tot, N_o] at hπ_sum ⊢
      linarith
  have hD_ne0 : ∀ i : Fin (m + 1),
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a_pts i - a_pts j)) ^ (π_all j) :
        Polynomial K).eval 0 ≠ 0 := fun i => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj).symm (ha_inj h))
  choose invD_all hinvD_all using fun i => powerSeries_unit_inv _ (hD_ne0 i)
  have hres0 := residue_sum_eq_zero a_pts ha_inj π_all P_tot hPtot_deg invD_all hinvD_all
  rw [Fin.sum_univ_castSucc] at hres0
  -- Identify the `Fin.last m` term with LHS
  have hlast_eq :
      (if π_all (Fin.last m) = 0 then (0 : K)
       else PowerSeries.coeff (π_all (Fin.last m) - 1)
         (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts (Fin.last m))) : Polynomial K) : PowerSeries K) *
           invD_all (Fin.last m))) =
      (∏ sp : Fin R, pfaffianList (cauchyPairEntry (Fin.snoc ζP (ζ_v ^ P)))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w))
            ⟨w_ev.1 sp, by simp⟩ (fun u => ⟨(I_ev u).1 sp, by simp⟩) w))) *
      (∏ sp : Fin R, pfaffianList (cauchyPairEntry (Fin.snoc ζb (ζ_v ^ b)))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_od.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_od.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w))
            ⟨w_od.1 sp, by simp⟩ (fun u => ⟨(I_od u).1 sp, by simp⟩) w))) *
      (∏ sp' : Fin (2 * R'), pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1)) (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1)) (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
            ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) := by
    have hπ_last : π_all (Fin.last m) = 1 := by simp [π_all]
    have ha_last : a_pts (Fin.last m) = ζ_v := by simp [a_pts]
    rw [hπ_last, if_neg one_ne_zero, Nat.sub_self, ha_last, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    have hinv0 : PowerSeries.constantCoeff (invD_all (Fin.last m)) =
        ((∏ j ∈ Finset.univ.erase (Fin.last m),
          (Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts j)) ^ (π_all j) : Polynomial K).eval 0)⁻¹ := by
      have h1 := congrArg PowerSeries.constantCoeff (hinvD_all (Fin.last m))
      rw [map_mul, map_one, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [hinv0]
    have her_last : Finset.univ.erase (Fin.last m) = Finset.univ.image Fin.castSucc := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      cases x using Fin.lastCases with
      | last => simp
      | cast u => exact ⟨fun _ => ⟨u, rfl⟩, fun _ => (Fin.castSucc_lt_last u).ne⟩
    have hD_last_val :
        (∏ j ∈ Finset.univ.erase (Fin.last m),
          (Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts j)) ^ (π_all j) : Polynomial K).eval 0 =
        (ζ_v - ζ o_c) ^ N_o * (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ (π_ev u)) *
        (∏ u : Fin m, (ζ_v ^ b - ζb u) ^ (π_od u)) * (∏ u : Fin m, (ζ_v - ζ u) ^ (π_B u)) := by
      rw [her_last, Polynomial.eval_prod, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
      have hterm : ∀ u : Fin m,
          ((Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts u.castSucc)) ^ (π_all u.castSucc) :
            Polynomial K).eval 0 =
          ((ζ_v - ζ u) ^ (if u = o_c then N_o else 0)) * ((ζ_v ^ P - ζP u) ^ (π_ev u)) *
          ((ζ_v ^ b - ζb u) ^ (π_od u)) * ((ζ_v - ζ u) ^ (π_B u)) := fun u => by
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          zero_add, a_pts, Fin.snoc_last, Fin.snoc_castSucc, π_all, Fin.lastCases_castSucc]
        rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]
        have hfP : (ζ_v - ζ u) ^ P = ζ_v ^ P - ζP u := by
          simpa only [frobPowHom_apply] using map_sub (frobPowHom K p e_P) ζ_v (ζ u)
        have hfb : (ζ_v - ζ u) ^ b = ζ_v ^ b - ζb u := by
          simpa only [frobPowHom_apply] using map_sub (frobPowHom K p e_b) ζ_v (ζ u)
        rw [hfP, hfb]; ring
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 3
      rw [Finset.prod_eq_single o_c]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hD_last_val]
    have hPev_ev' := hPev_ev (ζ_v ^ P) fun u => by
      simpa only [frobPowHom_apply] using (frobPowHom K p e_P).injective.ne (hζv u)
    have hPod_ev' := hPod_ev (ζ_v ^ b) fun u => by
      simpa only [frobPowHom_apply] using (frobPowHom K p e_b).injective.ne (hζv u)
    have hPB_ev' := hPB_ev ζ_v hζv
    have hPtot_ev : P_tot.eval ζ_v =
        c_H⁻¹ * numH.eval ζ_v * P_ev.eval (ζ_v ^ P) * P_od.eval (ζ_v ^ b) * P_B.eval ζ_v := by
      dsimp only [P_tot]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hPtot_ev, hPev_ev', hPod_ev', hPB_ev']
    have h1_ne : (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ (π_ev u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (sub_ne_zero.mpr (by
        simpa only [frobPowHom_apply] using (frobPowHom K p e_P).injective.ne (hζv u).symm))
    have h2_ne : (∏ u : Fin m, (ζ_v ^ b - ζb u) ^ (π_od u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (sub_ne_zero.mpr (by
        simpa only [frobPowHom_apply] using (frobPowHom K p e_b).injective.ne (hζv u).symm))
    have h3_ne : (∏ u : Fin m, (ζ_v - ζ u) ^ (π_B u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (sub_ne_zero.mpr (hζv u).symm)
    have hcancel_cH : c_H⁻¹ * numH.eval ζ_v * ((ζ_v - ζ o_c) ^ N_o)⁻¹ = 1 := by
      dsimp only [c_H]; field_simp [hnumH_ev_ne, hden_oc_ne]
    rw [mul_inv, mul_inv, mul_inv]
    let pEv : K := ∏ sp : Fin R, pfaffianList (cauchyPairEntry (Fin.snoc ζP (ζ_v ^ P)))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_ev.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_ev u).1 sp, (2 * i + 1)) w))
            ⟨w_ev.1 sp, by simp⟩ (fun u => ⟨(I_ev u).1 sp, by simp⟩) w))
    let pOd : K := ∏ sp : Fin R, pfaffianList (cauchyPairEntry (Fin.snoc ζb (ζ_v ^ b)))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_od.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_od.1 sp, (2 * i + 1)) (fun u => ∑ i ∈ (I_od u).1 sp, (2 * i + 1)) w))
            ⟨w_od.1 sp, by simp⟩ (fun u => ⟨(I_od u).1 sp, by simp⟩) w))
    let pB : K := ∏ sp' : Fin (2 * R'), pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
        (cauchyVerts (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1)) (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
          (fun w => Fin.lastCases (motive := fun w => StrictPart (Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1)) (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
            ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))
    change c_H⁻¹ * numH.eval ζ_v *
        ((∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_ev u) * pEv) *
        ((∏ u : Fin m, (ζ_v ^ b - ζb u) ^ π_od u) * pOd) *
        ((∏ u : Fin m, (ζ_v - ζ u) ^ π_B u) * pB) *
        (((ζ_v - ζ o_c) ^ N_o)⁻¹ * (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_ev u)⁻¹ *
          (∏ u : Fin m, (ζ_v ^ b - ζb u) ^ π_od u)⁻¹ * (∏ u : Fin m, (ζ_v - ζ u) ^ π_B u)⁻¹) =
        pEv * pOd * pB
    calc _ = (c_H⁻¹ * numH.eval ζ_v * ((ζ_v - ζ o_c) ^ N_o)⁻¹) *
            ((∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_ev u) * (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_ev u)⁻¹) *
            ((∏ u : Fin m, (ζ_v ^ b - ζb u) ^ π_od u) * (∏ u : Fin m, (ζ_v ^ b - ζb u) ^ π_od u)⁻¹) *
            ((∏ u : Fin m, (ζ_v - ζ u) ^ π_B u) * (∏ u : Fin m, (ζ_v - ζ u) ^ π_B u)⁻¹) * (pEv * pOd * pB) := by ring
      _ = pEv * pOd * pB := by rw [hcancel_cH, mul_inv_cancel₀ h1_ne, mul_inv_cancel₀ h2_ne, mul_inv_cancel₀ h3_ne]; ring
  rw [hlast_eq] at hres0
  have hLHS_eq : _ = - ∑ u : Fin m,
      (if π_all u.castSucc = 0 then (0 : K)
       else PowerSeries.coeff (π_all u.castSucc - 1)
         (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts u.castSucc)) : Polynomial K) : PowerSeries K) *
           invD_all u.castSucc)) := eq_neg_of_add_eq_zero_right hres0
  rw [hLHS_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- Identify `- Res_{ζ u}` with the target `u` term!
  let M_int : ℤ := (P * π_ev u + b * π_od u + π_B u : ℤ) + J_max u
  have hE_rel : (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) + 2 * J_max u =
      2 * M_int + (P * δ_ev u + b * δ_od u + δ_B u : ℤ) := by
    have h1 : (E_ev u + M_ev : ℤ) = 2 * (π_ev u : ℤ) + (δ_ev u : ℤ) := by exact_mod_cast (hPev_par u).symm
    have h2 : (E_od u + M_od : ℤ) = 2 * (π_od u : ℤ) + (δ_od u : ℤ) := by exact_mod_cast (hPod_par u).symm
    have h3 : (E_B u + M_B : ℤ) = 2 * (π_B u : ℤ) + (δ_B u : ℤ) := by exact_mod_cast (hPB_par u).symm
    have hs : (P * (E_ev u + M_ev) + b * (E_od u + M_od) + E_B u + M_B : ℤ) =
        (P : ℤ) * (E_ev u + M_ev : ℤ) + (b : ℤ) * (E_od u + M_od : ℤ) + (E_B u + M_B : ℤ) := by ring
    dsimp only [M_int]; rw [hs, h1, h2, h3]; ring
  -- Local inverse factorizations
  have hDev_ne0 : (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_ev v) :
      Polynomial K).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (hζP h))
  have hDod_ne0 : (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζb u - ζb v)) ^ (π_od v) :
      Polynomial K).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (hζb h))
  have hDB_ne0 : (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) :
      Polynomial K).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (hζ h))
  obtain ⟨invDev, hinvDev⟩ := powerSeries_unit_inv _ hDev_ne0
  obtain ⟨invDod, hinvDod⟩ := powerSeries_unit_inv _ hDod_ne0
  obtain ⟨invDB, hinvDB⟩ := powerSeries_unit_inv _ hDB_ne0
  let S_ev : PowerSeries K := ((P_ev.comp (Polynomial.X + Polynomial.C (ζP u)) : Polynomial K) : PowerSeries K) * invDev
  let S_od : PowerSeries K := ((P_od.comp (Polynomial.X + Polynomial.C (ζb u)) : Polynomial K) : PowerSeries K) * invDod
  let S_B : PowerSeries K := ((P_B.comp (Polynomial.X + Polynomial.C (ζ u)) : Polynomial K) : PowerSeries K) * invDB
  have hinv_u : invD_all u.castSucc = invDenH u * powExpand P hP invDev * powExpand b hb invDod * invDB := by
    apply powerSeries_inv_unique (hinvD_all u.castSucc)
    have her_u : Finset.univ.erase u.castSucc = insert (Fin.last m) ((Finset.univ.erase u).image Fin.castSucc) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      cases x using Fin.lastCases with
      | last => exact ⟨fun _ => Or.inl rfl, fun _ => (Fin.castSucc_lt_last u).ne'⟩
      | cast v =>
        constructor
        · intro hv; exact Or.inr ⟨v, fun h => hv (congrArg Fin.castSucc h), rfl⟩
        · rintro (h | ⟨v', hv', heq⟩)
          · exact ((Fin.castSucc_lt_last v).ne h).elim
          · exact fun h => hv' (Fin.castSucc_injective m (heq.trans h))
    have hlast_not : Fin.last m ∉ (Finset.univ.erase u).image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]; intro v _; exact (Fin.castSucc_lt_last v).ne
    have hpoly_fac :
        (∏ j ∈ Finset.univ.erase u.castSucc,
          (Polynomial.X + Polynomial.C (a_pts u.castSucc - a_pts j)) ^ (π_all j) : Polynomial K) =
        denH_u u *
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X ^ P + Polynomial.C (ζP u - ζP v)) ^ (π_ev v)) *
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X ^ b + Polynomial.C (ζb u - ζb v)) ^ (π_od v)) *
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v)) := by
      rw [her_u, Finset.prod_insert hlast_not,
          Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
      simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc, π_all, Fin.lastCases_last, Fin.lastCases_castSucc, pow_one]
      have hsplit : ∀ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (P * π_ev v + b * π_od v + π_B v + if v = o_c then N_o else 0) =
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (if v = o_c then N_o else 0) *
          (Polynomial.X ^ P + Polynomial.C (ζP u - ζP v)) ^ (π_ev v) *
          (Polynomial.X ^ b + Polynomial.C (ζb u - ζb v)) ^ (π_od v) *
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) := fun v _ => by
        rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]
        have hfP : (Polynomial.X + Polynomial.C (ζ u - ζ v) : Polynomial K) ^ P =
            Polynomial.X ^ P + Polynomial.C (ζP u - ζP v) := by
          rw [add_pow_char_pow, ← Polynomial.C_pow]
          congr 2; simpa only [frobPowHom_apply] using map_sub (frobPowHom K p e_P) (ζ u) (ζ v)
        have hfb : (Polynomial.X + Polynomial.C (ζ u - ζ v) : Polynomial K) ^ b =
            Polynomial.X ^ b + Polynomial.C (ζb u - ζb v) := by
          rw [add_pow_char_pow, ← Polynomial.C_pow]
          congr 2; simpa only [frobPowHom_apply] using map_sub (frobPowHom K p e_b) (ζ u) (ζ v)
        rw [hfP, hfb]; ring
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hoc_fac : (Polynomial.X + Polynomial.C (ζ u - ζ_v)) *
          (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (if v = o_c then N_o else 0)) =
          denH_u u := by
        dsimp only [denH_u]; by_cases hoc : u = o_c
        · rw [if_pos hoc]
          have h1 : ∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (if v = o_c then N_o else 0) = 1 :=
            Finset.prod_eq_one fun v hv => by
              have hne : v ≠ o_c := by rw [← hoc]; exact Finset.ne_of_mem_erase hv
              simp [hne]
          rw [h1, mul_one]
        · rw [if_neg hoc, Finset.prod_eq_single o_c]
          · simp
          · intro v _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hoc, Finset.mem_univ _⟩)).elim
      rw [← hoc_fac]; ring
    have hpowEv : ((∏ v ∈ Finset.univ.erase u, (Polynomial.X ^ P + Polynomial.C (ζP u - ζP v)) ^ (π_ev v) :
        Polynomial K) : PowerSeries K) =
        powExpand P hP ((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_ev v) :
          Polynomial K) : PowerSeries K) := by
      rw [poly_coe_prod, poly_coe_prod, powExpand_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [powExpand_poly, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hpowOd : ((∏ v ∈ Finset.univ.erase u, (Polynomial.X ^ b + Polynomial.C (ζb u - ζb v)) ^ (π_od v) :
        Polynomial K) : PowerSeries K) =
        powExpand b hb ((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζb u - ζb v)) ^ (π_od v) :
          Polynomial K) : PowerSeries K) := by
      rw [poly_coe_prod, poly_coe_prod, powExpand_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [powExpand_poly, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hpoly_fac, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, hpowEv, hpowOd]
    calc _ = ((denH_u u : PowerSeries K) * invDenH u) *
            (powExpand P hP (((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_ev v) : Polynomial K) : PowerSeries K) * invDev)) *
            (powExpand b hb (((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζb u - ζb v)) ^ (π_od v) : Polynomial K) : PowerSeries K) * invDod)) *
            (((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) : Polynomial K) : PowerSeries K) * invDB) := by
              rw [powExpand_mul, powExpand_mul]; ring
      _ = 1 := by rw [hinvDenH u, hinvDev, hinvDod, hinvDB, powExpand_one, powExpand_one]; ring
  have hprod_u :
      (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts u.castSucc)) : Polynomial K) : PowerSeries K) *
        invD_all u.castSucc) =
      (if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1) *
      (H_loc u * (powExpand P hP S_ev * powExpand b hb S_od * S_B)) := by
    have ha_u : a_pts u.castSucc = ζ u := by simp [a_pts]
    rw [ha_u, hinv_u]
    dsimp only [P_tot]
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.C_comp, hnumH_comp u]
    simp only [Polynomial.coe_mul, Polynomial.coe_C]
    rw [powExpand_comp_shift_charP p e_P P_ev (ζ u), powExpand_comp_shift_charP p e_b P_od (ζ u)]
    have hif_coe : (((if u ∈ seams then Polynomial.X ^ (L_cut - 1) else (1 : Polynomial K)) : Polynomial K) :
        PowerSeries K) = if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1 := by
      split_ifs <;> simp
    rw [hif_coe]
    dsimp only [H_loc, S_ev, S_od, S_B, ζP, ζb]
    rw [powExpand_mul, powExpand_mul]; ring
  by_cases hMneg : M_int < 0
  · have hLHS0 : - (if π_all u.castSucc = 0 then (0 : K)
        else PowerSeries.coeff (π_all u.castSucc - 1)
          (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts u.castSucc)) : Polynomial K) : PowerSeries K) *
            invD_all u.castSucc)) = 0 := by
      by_cases hπ0 : π_all u.castSucc = 0
      · simp [hπ0]
      · rw [if_neg hπ0, hprod_u]
        have hu_seam : u ∈ seams := by
          by_contra hns; dsimp only [M_int, J_max] at hMneg; dsimp only [π_all] at hπ0
          by_cases hoc : u = o_c
          · rw [if_pos hoc] at hMneg
            have h0 : (0 : ℤ) ≤ (seams.card : ℤ) * ((L_cut : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by omega)
            have h1 : (0 : ℤ) ≤ (P * π_ev u + b * π_od u + π_B u : ℤ) := by positivity
            linarith
          · rw [if_neg hoc, if_neg hns] at hMneg
            simp only [Fin.lastCases_castSucc, if_neg hoc, add_zero] at hπ0
            have h1 : (1 : ℤ) ≤ (P * π_ev u + b * π_od u + π_B u : ℤ) := by exact_mod_cast (show 1 ≤ P * π_ev u + b * π_od u + π_B u by omega)
            linarith
        have hu_noc : u ≠ o_c := fun h => ho (h ▸ hu_seam)
        have hlt_L : π_all u.castSucc - 1 < L_cut - 1 := by
          dsimp only [M_int, J_max, π_all] at hMneg hπ0 ⊢
          simp only [Fin.lastCases_castSucc, if_neg hu_noc, if_pos hu_seam, add_zero] at hMneg hπ0 ⊢
          have h1 : (P * π_ev u + b * π_od u + π_B u : ℤ) < (L_cut : ℤ) := by linarith
          have h2 : P * π_ev u + b * π_od u + π_B u < L_cut := by exact_mod_cast h1
          omega
        rw [if_pos hu_seam, PowerSeries.coeff_mul]
        have hz : ∑ x ∈ Finset.antidiagonal (π_all u.castSucc - 1),
            PowerSeries.coeff x.1 ((PowerSeries.X : PowerSeries K) ^ (L_cut - 1)) *
            PowerSeries.coeff x.2 (H_loc u * (powExpand P hP S_ev * powExpand b hb S_od * S_B)) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have := Finset.mem_antidiagonal.mp hx
            rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
        rw [hz, neg_zero]
    rw [hLHS0]; symm
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun E'_ev _ => Finset.sum_eq_zero fun E'_od _ => Finset.sum_eq_zero fun E'_B _ => ?_
    split_ifs with hcond
    · have hbad : E'_ev.1 < δ_ev u ∨ E'_od.1 < δ_od u ∨ E'_B.1 < δ_B u := by
        by_contra hok; push Not at hok
        have h1 : P * δ_ev u ≤ P * E'_ev.1 := Nat.mul_le_mul_left P hok.1
        have h2 : b * δ_od u ≤ b * E'_od.1 := Nat.mul_le_mul_left b hok.2.1
        have hle := le_trans hcond.1 (le_of_eq hE_rel); omega
      rcases hbad with h1 | h2 | h3
      · rw [single_species_sum_zero_of_bad ζP E_ev M_ev I_ev w_ev u E'_ev.1 (Or.inl h1), mul_zero, zero_mul, zero_mul]
      · rw [single_species_sum_zero_of_bad ζb E_od M_od I_od w_od u E'_od.1 (Or.inl h2), mul_zero, zero_mul]
      · rw [twin_sum_zero_of_bad ζ E_B M_B I_B w_B u E'_B.1 (Or.inl h3), mul_zero]
    · rfl
  · have hMnn : 0 ≤ M_int := by omega
    let M_nat : ℕ := Int.toNat M_int
    have hM_eq : (M_nat : ℤ) = M_int := Int.toNat_of_nonneg hMnn
    have hπ_pos : π_all u.castSucc ≠ 0 := by
      dsimp only [π_all, M_int, J_max] at hMnn ⊢
      simp only [Fin.lastCases_castSucc]
      split_ifs at hMnn ⊢ with hoc hus <;> omega
    rw [if_neg hπ_pos, hprod_u]
    have hcoeff_shift :
        PowerSeries.coeff (π_all u.castSucc - 1)
          ((if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1) *
            (H_loc u * (powExpand P hP S_ev * powExpand b hb S_od * S_B))) =
        PowerSeries.coeff M_nat (H_loc u * (powExpand P hP S_ev * powExpand b hb S_od * S_B)) := by
      by_cases hus : u ∈ seams
      · have hu_noc : u ≠ o_c := fun h => ho (h ▸ hus)
        have hidx : π_all u.castSucc - 1 = (L_cut - 1) + M_nat := by
          dsimp only [π_all, M_int, J_max] at hM_eq ⊢
          simp only [Fin.lastCases_castSucc, if_neg hu_noc, if_pos hus, add_zero] at hM_eq ⊢; omega
        rw [if_pos hus, hidx, PowerSeries.coeff_mul, Finset.sum_eq_single (L_cut - 1, M_nat)]
        · simp
        · rintro ⟨x, y⟩ hxy hne; have := Finset.mem_antidiagonal.mp hxy
          rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne (Prod.ext h (by omega))), zero_mul]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
      · have hidx : π_all u.castSucc - 1 = M_nat := by
          dsimp only [π_all, M_int, J_max, N_o] at hM_eq ⊢
          simp only [Fin.lastCases_castSucc, if_neg hus] at hM_eq ⊢
          by_cases hoc : u = o_c
          · rw [if_pos hoc] at hM_eq ⊢
            have hsub : P * π_ev u + b * π_od u + π_B u + (seams.card * (L_cut - 1) + 1) - 1 =
                P * π_ev u + b * π_od u + π_B u + seams.card * (L_cut - 1) := by omega
            rw [hsub]
            have hZ : ((P * π_ev u + b * π_od u + π_B u + seams.card * (L_cut - 1) : ℕ) : ℤ) = (M_nat : ℤ) := by
              rw [hM_eq]; push_cast; rw [Nat.cast_sub hL]; push_cast; ring
            exact_mod_cast hZ
          · rw [if_neg hoc] at hM_eq ⊢
            have hpos : 1 ≤ P * π_ev u + b * π_od u + π_B u := by
              have : (0 : ℤ) ≤ (M_nat : ℤ) := by positivity
              have : (1 : ℤ) ≤ (P * π_ev u + b * π_od u + π_B u : ℤ) := by linarith
              exact_mod_cast this
            have hZ : ((P * π_ev u + b * π_od u + π_B u + 0 - 1 : ℕ) : ℤ) = (M_nat : ℤ) := by
              rw [hM_eq, add_zero, Nat.cast_sub hpos]; push_cast; ring
            exact_mod_cast hZ
        rw [if_neg hus, one_mul, hidx]
    rw [hcoeff_shift]
    let signEv : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin m => u.1 < w.1),
      ((∑ i ∈ w_ev.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2))
    let signOd : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin m => u.1 < w.1),
      ((∑ i ∈ w_od.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2))
    have hsign_mul : signEv * signOd =
        (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin m => u.1 < w.1),
          (((∑ i ∈ w_ev.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2) +
           ((∑ i ∈ w_od.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2))) := by
      dsimp only [signEv, signOd]; rw [← pow_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun sp _ => (Finset.sum_add_distrib).symm
    rw [← hsign_mul]
    exact (part11a_reindex_u P b hP hb m ζP ζb ζ R R' E_ev E_od E_B M_ev M_od M_B
      I_ev w_ev I_od w_od I_B w_B u (J_max u) (H_loc u) S_ev S_od S_B
      (π_ev u) (δ_ev u) (π_od u) (δ_od u) (π_B u) (δ_B u) M_nat rfl rfl rfl
      (hPev_par u) (hPod_par u) (hPB_par u) hM_eq signEv signOd
      (fun k => hPev_coeff u invDev hinvDev k)
      (fun k => hPod_coeff u invDod hinvDod k)
      (fun k => hPB_coeff u invDB hinvDB k)).symm

private lemma pfaff_map_list {K α β : Type} [CommRing K] (M : β → β → K) (f : α → β) (l : List α) :
    pfaffianList M (l.map f) = pfaffianList (fun x y => M (f x) (f y)) l := by
  suffices ∀ n : ℕ, ∀ l' : List α, l'.length = n →
      pfaffianList M (l'.map f) = pfaffianList (fun x y => M (f x) (f y)) l' from this l.length l rfl
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l' hl'; match l' with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      let tail := b :: rest
      have hlen : (f b :: rest.map f).length = tail.length := by simp [tail]
      simp only [List.map_cons, pfaffianList]
      refine Finset.sum_nbij
        (fun j : Fin (f b :: rest.map f).length => (⟨j.1, hlen ▸ j.2⟩ : Fin tail.length))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg (Fin.val (n := tail.length)) h))
        (fun j _ => ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => ?_)
      have hget : (f b :: rest.map f).get j = f (tail.get ⟨j.1, hlen ▸ j.2⟩) := by
        change (tail.map f).get ⟨j.1, by simpa [tail] using j.2⟩ = _; simp [List.get_eq_getElem]
      have herase : (f b :: rest.map f).eraseIdx j.1 = (tail.eraseIdx j.1).map f := by
        have hmap_er : ∀ (xs : List α) (k : ℕ), (xs.map f).eraseIdx k = (xs.eraseIdx k).map f := by
          intro xs; induction xs with
          | nil => intro k; simp
          | cons x xs' ih' => intro k; cases k with | zero => simp | succ k' => simp [ih' k']
        exact hmap_er tail j.1
      rw [hget, herase]; congr 1
      exact ih _ (by
        have hlt : j.1 < tail.length := hlen ▸ j.2
        rw [List.length_eraseIdx_of_lt hlt]; simp only [List.length_cons, tail] at hl' ⊢; omega) _ rfl

private lemma pfaff_restrict_active {K : Type} [Field K] {S : ℕ} (ζ : Fin S → K)
    (active : Finset (Fin S)) (eAct : active ≃ Fin active.card)
    (m : Fin S → ℕ) (I : ∀ w : Fin S, StrictPart (m w))
    (hsupp : ∀ w : Fin S, w ∉ active → m w = 0)
    (hmon : ∀ a b : active, a.1 < b.1 → (eAct a).1 < (eAct b).1) :
    pfaffianList (cauchyPairEntry ζ) (cauchyVerts I) =
    pfaffianList (cauchyPairEntry (fun i => ζ (eAct.symm i).1))
      (cauchyVerts (m := fun i => m (eAct.symm i).1) (fun i => I (eAct.symm i).1)) := by
  have hzero_I : ∀ w : Fin S, w ∉ active → (I w).1 = ∅ := by
    intro w hw; have htot : ∑ i ∈ (I w).1, (2 * i + 1) = 0 := (I w).2.trans (hsupp w hw)
    by_contra hne; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hx; omega
  let f : Fin active.card × ℕ → Fin S × ℕ := fun p => ((eAct.symm p.1).1, p.2)
  have hlist_eq : cauchyVerts I = (cauchyVerts (m := fun i => m (eAct.symm i).1)
      (fun i => I (eAct.symm i).1)).map f := by
    have hsort : (List.finRange S).filter (fun w => decide (w ∈ active)) =
        (List.finRange active.card).map (fun i => (eAct.symm i).1) := by
      have hperm : ((List.finRange S).filter (fun w => decide (w ∈ active))).Perm
          ((List.finRange active.card).map (fun i => (eAct.symm i).1)) := by
        refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
        · exact (List.nodup_finRange S).filter _
        · exact (List.nodup_finRange _).map (fun a b h => eAct.symm.injective (Subtype.ext h))
        · intro w; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
          constructor
          · intro hw; exact ⟨eAct ⟨w, hw⟩, by simp⟩
          · rintro ⟨i, rfl⟩; exact (eAct.symm i).2
      have hpw1 : ((List.finRange S).filter (fun w => decide (w ∈ active))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange S).filter _
      have hpw2 : ((List.finRange active.card).map (fun i => (eAct.symm i).1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange active.card).imp fun {a b} hab => ?_
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact (ne_of_lt hab) (eAct.symm.injective (Subtype.ext heq)).symm
        · have h1 := hmon (eAct.symm b) (eAct.symm a) hlt
          simp only [Equiv.apply_symm_apply] at h1; exact not_lt_of_gt hab h1
      exact hperm.eq_of_pairwise' hpw1 hpw2
    unfold cauchyVerts
    have hfilt : (List.finRange S).flatMap (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) =
        ((List.finRange S).filter (fun w => decide (w ∈ active))).flatMap
          (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) := by
      have hgen : ∀ l : List (Fin S),
          l.flatMap (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) =
          (l.filter (fun w => decide (w ∈ active))).flatMap
            (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih => by_cases ha : a ∈ active <;> simp [ha, ih, hzero_I]
      exact hgen _
    rw [hfilt, hsort, List.flatMap_map, List.map_flatMap]
    congr 1; funext i; rw [List.map_map]; rfl
  rw [hlist_eq, pfaff_map_list]
  have hM_eq : (fun x y : Fin active.card × ℕ => cauchyPairEntry ζ (f x) (f y)) =
      cauchyPairEntry (fun i => ζ (eAct.symm i).1) := by
    funext x y; simp only [cauchyPairEntry, f]
    have hiff : (eAct.symm x.1).1 = (eAct.symm y.1).1 ↔ x.1 = y.1 :=
      ⟨fun h => eAct.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
    by_cases h : x.1 = y.1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (hiff.not.mpr h), if_neg h]
  rw [hM_eq]

private lemma pfaff_extract_v_last {K : Type} [Field K] {S : ℕ} (ζ : Fin S → K)
    (active : Finset (Fin S)) (v : Fin S) (hv : v ∈ active)
    (eAct' : ↥(active.erase v) ≃ Fin (active.erase v).card)
    (hmon' : ∀ a b : ↥(active.erase v), a.1 < b.1 → (eAct' a).1 < (eAct' b).1)
    (m : Fin S → ℕ) (I : ∀ w : Fin S, StrictPart (m w))
    (hsupp : ∀ w : Fin S, w ∉ active → m w = 0) :
    let m' := (active.erase v).card
    let ζ' : Fin m' → K := fun i => ζ (eAct'.symm i).1
    pfaffianList (cauchyPairEntry ζ) (cauchyVerts I) =
    (-1 : K) ^ (((I v).1.card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), ((I w).1.card % 2)) *
    pfaffianList (cauchyPairEntry (Fin.snoc ζ' (ζ v)))
      (cauchyVerts
        (m := fun x => Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x)
        (fun x => Fin.lastCases
          (motive := fun x => StrictPart (Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x))
          ⟨(I v).1, by simp [(I v).2]⟩ (fun i => ⟨(I (eAct'.symm i).1).1, by simp [(I _).2]⟩) x)) := by
  intro m' ζ'
  have hzero_I : ∀ w : Fin S, w ∉ active → (I w).1 = ∅ := by
    intro w hw; have htot : ∑ i ∈ (I w).1, (2 * i + 1) = 0 := (I w).2.trans (hsupp w hw)
    by_contra hne; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hx; omega
  let L_lt : List (Fin S × ℕ) :=
    ((List.finRange S).filter (fun w => decide (w < v))).flatMap (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g))
  let L_v : List (Fin S × ℕ) := ((I v).1.sort (· ≤ ·)).map fun g => (v, g)
  let L_gt : List (Fin S × ℕ) :=
    ((List.finRange S).filter (fun w => decide (v < w))).flatMap (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g))
  have hfr_split : List.finRange S =
      (List.finRange S).filter (fun w => decide (w < v)) ++ [v] ++
      (List.finRange S).filter (fun w => decide (v < w)) := by
    have hperm : (List.finRange S).Perm
        ((List.finRange S).filter (fun w => decide (w < v)) ++ [v] ++
         (List.finRange S).filter (fun w => decide (v < w))) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange S) ?_).mpr ?_
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨(List.nodup_finRange S).filter _, List.nodup_singleton v, ?_⟩,
                (List.nodup_finRange S).filter _, ?_⟩
        · intro x hx y hy; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
          simp only [List.mem_singleton] at hy; subst hy; exact ne_of_lt hx
        · intro x hx y hy
          simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_singleton] at hx hy
          rcases hx with hlt | rfl; exact ne_of_lt (lt_trans hlt hy); exact ne_of_lt hy
      · intro x; simp only [List.mem_finRange, List.mem_append, List.mem_filter, true_and,
          decide_eq_true_eq, List.mem_singleton, true_iff]
        rcases lt_trichotomy x v with h1 | rfl | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h2
    have hpw : ((List.finRange S).filter (fun w => decide (w < v)) ++ [v] ++
        (List.finRange S).filter (fun w => decide (v < w))).Pairwise (· < ·) := by
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨(List.pairwise_lt_finRange S).filter _, List.pairwise_singleton _ _, ?_⟩,
              (List.pairwise_lt_finRange S).filter _, ?_⟩
      · intro x hx y hy; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy; subst hy; exact hx
      · intro x hx y hy
        simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_singleton] at hx hy
        rcases hx with hlt | rfl; exact lt_trans hlt hy; exact hy
    exact hperm.eq_of_pairwise' (List.pairwise_lt_finRange S) hpw
  have hcv_eq : cauchyVerts I = L_lt ++ L_v ++ L_gt := by
    unfold cauchyVerts; conv_lhs => rw [hfr_split]
    simp [L_lt, L_v, L_gt, List.flatMap_append]
  rw [hcv_eq, pfaffianList_swap_mid (cauchyPairEntry ζ) (cauchyPairEntry_skew ζ) L_gt L_lt L_v]
  have hlen_v : L_v.length = (I v).1.card := by simp [L_v]
  have hlen_gt : L_gt.length = ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (I w).1.card := by
    dsimp only [L_gt]; rw [List.length_flatMap]
    have h1 : (((List.finRange S).filter (fun w => decide (v < w))).map fun w =>
        (((I w).1.sort (· ≤ ·)).map fun g => (w, g)).length).sum =
        (((List.finRange S).filter (fun w => decide (v < w))).map fun w => (I w).1.card).sum := by
      congr 1; refine List.map_congr_left fun w _ => by simp
    rw [h1, ← List.sum_toFinset _ ((List.nodup_finRange S).filter _)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp
  have hsign : (-1 : K) ^ (L_v.length * L_gt.length) =
      (-1 : K) ^ (((I v).1.card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), ((I w).1.card % 2)) := by
    rw [hlen_v, hlen_gt]
    refine neg_one_pow_eq_of_mod2 ?_
    rw [Nat.mul_mod, sum_mod2_eq _ (fun w => (I w).1.card) (fun w => (I w).1.card % 2) (fun _ _ => by simp)]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
  rw [hsign]; congr 1
  -- Map `Fin (m' + 1) × ℕ → Fin S × ℕ` matching `L_lt ++ L_gt ++ L_v`!
  let f : Fin (m' + 1) × ℕ → Fin S × ℕ := fun p =>
    (Fin.lastCases v (fun i => (eAct'.symm i).1) p.1, p.2)
  have hmap_eq : L_lt ++ L_gt ++ L_v =
      (cauchyVerts
        (m := fun x => Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x)
        (fun x => Fin.lastCases
          (motive := fun x => StrictPart (Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x))
          ⟨(I v).1, by simp [(I v).2]⟩ (fun i => ⟨(I (eAct'.symm i).1).1, by simp [(I _).2]⟩) x)).map f := by
    have hsort' : ((List.finRange S).filter (fun w => decide (w < v)) ++
        (List.finRange S).filter (fun w => decide (v < w))).filter (fun w => decide (w ∈ active)) =
        (List.finRange m').map (fun i => (eAct'.symm i).1) := by
      have hperm : (((List.finRange S).filter (fun w => decide (w < v)) ++
          (List.finRange S).filter (fun w => decide (v < w))).filter (fun w => decide (w ∈ active))).Perm
          ((List.finRange m').map (fun i => (eAct'.symm i).1)) := by
        refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
        · refine List.Nodup.filter _ (List.nodup_append.mpr ⟨(List.nodup_finRange S).filter _,
            (List.nodup_finRange S).filter _, fun x hx y hy => ?_⟩)
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
          exact ne_of_lt (lt_trans hx hy)
        · exact (List.nodup_finRange m').map (fun a b h => eAct'.symm.injective (Subtype.ext h))
        · intro w; simp only [List.mem_filter, List.mem_append, List.mem_finRange, true_and,
            decide_eq_true_eq, List.mem_map]
          constructor
          · rintro ⟨hlt | hgt, hact⟩
            · exact ⟨eAct' ⟨w, Finset.mem_erase.mpr ⟨ne_of_lt hlt, hact⟩⟩, by simp⟩
            · exact ⟨eAct' ⟨w, Finset.mem_erase.mpr ⟨ne_of_gt hgt, hact⟩⟩, by simp⟩
          · rintro ⟨i, rfl⟩
            have hi := Finset.mem_erase.mp (eAct'.symm i).2
            exact ⟨lt_or_gt_of_ne hi.1, hi.2⟩
      have hpw1 : (((List.finRange S).filter (fun w => decide (w < v)) ++
          (List.finRange S).filter (fun w => decide (v < w))).filter (fun w => decide (w ∈ active))).Pairwise (· < ·) := by
        refine List.Pairwise.filter _ (List.pairwise_append.mpr ⟨(List.pairwise_lt_finRange S).filter _,
          (List.pairwise_lt_finRange S).filter _, fun x hx y hy => ?_⟩)
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
        exact lt_trans hx hy
      have hpw2 : ((List.finRange m').map (fun i => (eAct'.symm i).1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange m').imp fun {a b} hab => ?_
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact (ne_of_lt hab) (eAct'.symm.injective (Subtype.ext heq)).symm
        · have h1 := hmon' (eAct'.symm b) (eAct'.symm a) hlt
          simp only [Equiv.apply_symm_apply] at h1; exact not_lt_of_gt hab h1
      exact hperm.eq_of_pairwise' hpw1 hpw2
    have hfilt : ∀ l : List (Fin S),
        l.flatMap (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g)) =
        (l.filter (fun w => decide (w ∈ active))).flatMap (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g)) := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih => by_cases ha : a ∈ active <;> simp [ha, ih, hzero_I]
    have hLHS_r : L_lt ++ L_gt = ((List.finRange m').map (fun i => (eAct'.symm i).1)).flatMap
        (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g)) := by
      dsimp only [L_lt, L_gt]; rw [← List.flatMap_append, hfilt, hsort']
    rw [hLHS_r]
    unfold cauchyVerts
    have hfr_succ : List.finRange (m' + 1) = (List.finRange m').map Fin.castSucc ++ [Fin.last m'] := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_finRange]
      by_cases hi : i < m'
      · rw [List.getElem_append_left (by simp [hi])]; simp [Fin.castSucc]
      · have hie : i = m' := by simp only [List.length_finRange] at hi1; omega
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : i - ((List.finRange m').map Fin.castSucc).length = 0 := by simp; omega
        simp only [hsub, List.getElem_singleton]; exact Fin.ext (by simp [hie])
    rw [hfr_succ, List.flatMap_append, List.map_append, List.flatMap_map, List.map_flatMap, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun i _ => ?_
      have hci : (Fin.lastCases (motive := fun x => StrictPart (Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x))
          ⟨(I v).1, by simp [(I v).2]⟩ (fun i => ⟨(I (eAct'.symm i).1).1, by simp [(I _).2]⟩) (Fin.castSucc i)).1 =
          (I (eAct'.symm i).1).1 := by simp [Fin.lastCases_castSucc]
      simp only [List.map_map, hci]
      refine List.map_congr_left fun g _ => by simp [f]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
      have hlv : (Fin.lastCases (motive := fun x => StrictPart (Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x))
          ⟨(I v).1, by simp [(I v).2]⟩ (fun i => ⟨(I (eAct'.symm i).1).1, by simp [(I _).2]⟩) (Fin.last m')).1 =
          (I v).1 :=
        congrArg Subtype.val (@Fin.lastCases_last m'
          (fun x => StrictPart (Fin.lastCases (m v) (fun i => m (eAct'.symm i).1) x))
          ⟨(I v).1, by simp [(I v).2]⟩ (fun i => ⟨(I (eAct'.symm i).1).1, by simp [(I _).2]⟩))
      rw [hlv]
      dsimp only [L_v, f]; refine List.map_congr_left fun g _ => by simp
  rw [hmap_eq, pfaff_map_list]
  have hM_eq : (fun x y : Fin (m' + 1) × ℕ => cauchyPairEntry ζ (f x) (f y)) =
      cauchyPairEntry (Fin.snoc ζ' (ζ v)) := by
    let ζs : Fin (m' + 1) → K := Fin.snoc ζ' (ζ v)
    let idxMap : Fin (m' + 1) → Fin S := Fin.lastCases v (fun i => (eAct'.symm i).1)
    have hidx_last : idxMap (Fin.last m') = v := Fin.lastCases_last
    have hidx_cast : ∀ i : Fin m', idxMap (Fin.castSucc i) = (eAct'.symm i).1 := fun i => Fin.lastCases_castSucc i
    change (fun x y : Fin (m' + 1) × ℕ => cauchyPairEntry ζ (idxMap x.1, x.2) (idxMap y.1, y.2)) = cauchyPairEntry ζs
    funext x y; simp only [cauchyPairEntry]
    have hfn : ∀ p : Fin (m' + 1), ζ (idxMap p) = ζs p := by
      intro p
      by_cases hp : p = Fin.last m'
      · subst hp; rw [hidx_last]; simp [ζs]
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hp; rw [hidx_cast]; simp [ζs, ζ']
    have hinj : Function.Injective idxMap := by
      intro a b hab
      by_cases ha : a = Fin.last m'
      · subst ha; rw [hidx_last] at hab
        by_cases hb : b = Fin.last m'
        · exact hb.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb; rw [hidx_cast] at hab
          exact ((Finset.mem_erase.mp (eAct'.symm j).2).1 hab.symm).elim
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha; rw [hidx_cast] at hab
        by_cases hb : b = Fin.last m'
        · subst hb; rw [hidx_last] at hab
          exact ((Finset.mem_erase.mp (eAct'.symm i).2).1 hab).elim
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb; rw [hidx_cast] at hab
          rw [eAct'.symm.injective (Subtype.ext hab)]
    have hiff : idxMap x.1 = idxMap y.1 ↔ x.1 = y.1 := ⟨fun h => hinj h, fun h => by rw [h]⟩
    by_cases h : x.1 = y.1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (hiff.not.mpr h), if_neg h, hfn x.1, hfn y.1]
  rw [hM_eq]

private lemma between_symm_diff_mod2 {S : ℕ} (v u : Fin S) (hne : u ≠ v) (f : Fin S → ℕ) :
    ((∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), f w) +
     (∑ w ∈ Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v), f w)) % 2 =
    (∑ w ∈ (if u < v then Finset.univ.filter (fun w : Fin S => u < w ∧ w < v)
            else Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u)), f w) % 2 := by
  by_cases huv : u < v
  · rw [if_pos huv]
    have hdisj : Disjoint (Finset.univ.filter (fun w : Fin S => u < w ∧ w < v))
        (Finset.univ.filter (fun w : Fin S => v < w)) := Finset.disjoint_left.mpr fun w h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact not_lt_of_gt h1.2 h2
    have hunion : Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v) =
        Finset.univ.filter (fun w : Fin S => u < w ∧ w < v) ∪
        Finset.univ.filter (fun w : Fin S => v < w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with hlt | hgt; exact Or.inl ⟨h1, hlt⟩; exact Or.inr hgt
      · rintro (⟨h1, h2⟩ | h3); exact ⟨h1, ne_of_lt h2⟩; exact ⟨lt_trans huv h3, ne_of_gt h3⟩
    rw [hunion, Finset.sum_union hdisj]; omega
  · rw [if_neg huv]
    have hvu : v < u := lt_of_le_of_ne (not_lt.mp huv) hne.symm
    have hdisj : Disjoint (Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u))
        (Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v)) := Finset.disjoint_left.mpr fun w h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact not_lt_of_ge h1.2 h2.1
    have hunion : Finset.univ.filter (fun w : Fin S => v < w) =
        Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u) ∪
        Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h1; by_cases h2 : w ≤ u; exact Or.inl ⟨h1, h2⟩
        exact Or.inr ⟨not_le.mp h2, ne_of_gt h1⟩
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩); exact h1; exact lt_trans hvu h2
    rw [hunion, Finset.sum_union hdisj]; omega

private lemma pfaff_restrict_subst_erase {K : Type} [Field K] {S : ℕ}
    (t : Fin S → K) (active : Finset (Fin S)) (v : Fin S)
    (eAct' : ↥(active.erase v) ≃ Fin (active.erase v).card)
    (hmon' : ∀ a c : ↥(active.erase v), a.1 < c.1 → (eAct' a).1 < (eAct' c).1)
    (i : Fin (active.erase v).card)
    (R : ℕ) (E : Fin S → ℕ) (I : ∀ w : Fin S, StrictPartPow R (E w))
    (hsupp : ∀ w : Fin S, w ∉ active → E w = 0)
    (E' : ℕ) (F : StrictPartPow R E') (sp : Fin R) :
    let u := (eAct'.symm i).1
    pfaffianList (cauchyPairEntry (fun j => t (eAct'.symm j).1))
      (cauchyVerts
        (m := fun j => if j = i then ∑ x ∈ F.1 sp, (2 * x + 1) else ∑ x ∈ (I (eAct'.symm j).1).1 sp, (2 * x + 1))
        (fun j => if hj : j = i then ⟨F.1 sp, by simp [hj]⟩ else ⟨(I (eAct'.symm j).1).1 sp, by simp [hj]⟩)) =
    pfaffianList (cauchyPairEntry t)
      (cauchyVerts
        (m := fun w => if w = u then ∑ x ∈ F.1 sp, (2 * x + 1) else if w = v then 0 else ∑ x ∈ (I w).1 sp, (2 * x + 1))
        (fun w => if hw : w = u then ⟨F.1 sp, by simp [hw]⟩
          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
          else ⟨(I w).1 sp, by simp [hw, hv']⟩)) := by
  intro u
  have hu_mem : u ∈ active.erase v := (eAct'.symm i).2
  symm
  refine (pfaff_restrict_active t (active.erase v) eAct' _ _ (fun w hw => ?_) hmon').trans ?_
  · have hwu : w ≠ u := fun h => hw (h ▸ hu_mem)
    rw [if_neg hwu]; split_ifs with hwv; rfl
    have hna : w ∉ active := fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
    have htot : ∑ sp' : Fin R, ∑ x ∈ (I w).1 sp', (2 * x + 1) = 0 := (I w).2.trans (hsupp w hna)
    have hle := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
    omega
  · congr 1; unfold cauchyVerts; congr 1; funext j; dsimp only
    have hne_v : (eAct'.symm j).1 ≠ v := (Finset.mem_erase.mp (eAct'.symm j).2).1
    have hiff : (eAct'.symm j).1 = u ↔ j = i := ⟨fun h => eAct'.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
    by_cases hj : j = i
    · subst hj; rw [dif_pos rfl, dif_pos rfl]
    · have hne_u : (eAct'.symm j).1 ≠ u := mt hiff.mp hj
      rw [dif_neg hne_u, dif_neg hne_v, dif_neg hj]

private lemma part11a_three_layer_H (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (e_P e_b S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (active : Finset (Fin S)) (v o_c : Fin S)
    (hv : v ∈ active) (ho : o_c ∈ active) (hvo : v ≠ o_c)
    (seams : Finset (Fin S)) (hseams_sub : seams ⊆ active)
    (ho_seams : o_c ∉ seams) (hv_seams : v ∉ seams)
    (L_cut : ℕ) (hL : 1 ≤ L_cut) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let P : ℕ := p ^ e_P
    let b : ℕ := p ^ e_b
    let active' : Finset (Fin S) := active.erase v
    let J_max : Fin S → ℤ := fun u =>
      if u = o_c then (seams.card * (L_cut - 1) : ℤ)
      else if u ∈ seams then -(L_cut : ℤ) else -1
    ∃ w_res : Fin S → ℤ → K,
      ∀ (R R' : ℕ) (E_ev E_od E_B : Fin S → ℕ)
        (I_ev : ∀ u : Fin S, StrictPartPow R (E_ev u))
        (I_od : ∀ u : Fin S, StrictPartPow R (E_od u))
        (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
        (∀ u : Fin S, u ∉ active → E_ev u = 0 ∧ E_od u = 0 ∧ E_B u = 0) →
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
            (cauchyVerts (m := fun w => ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
              (fun w => ⟨(I_ev w).1 sp, rfl⟩))) *
        (∏ sp : Fin R,
          pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
            (cauchyVerts (m := fun w => ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
              (fun w => ⟨(I_od w).1 sp, rfl⟩))) *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry ζ)
            (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
              (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
        ∑ u ∈ active',
          let between : Finset (Fin S) :=
            if u < v then Finset.univ.filter (fun w : Fin S => u < w ∧ w < v)
            else Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u)
          let signH : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ between,
            (((∑ i ∈ (I_ev v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2) +
             ((∑ i ∈ (I_od v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2)))
          let B_cap : ℕ := Int.toNat
            ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u)
          signH *
          ∑ E'_ev : Fin (B_cap / P + 1),
            ∑ E'_od : Fin (B_cap / b + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                      (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                   E'_ev.1 % 2 = (E_ev u + E_ev v) % 2 ∧
                   E'_od.1 % 2 = (E_od u + E_od v) % 2 ∧
                   E'_B.1 % 2 = (E_B u + E_B v) % 2 then
                  w_res u (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                    (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ)) / 2) *
                  (∑ F_ev : StrictPartPow R E'_ev.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_ev v).1 sp, (2 * i + 1)) (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
                        ⟨(I_ev u).1 sp, rfl⟩ ⟨(I_ev v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                            else if w = v then 0 else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩
                            else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                            else ⟨(I_ev w).1 sp, by simp [hw, hv']⟩)))) *
                  (∑ F_od : StrictPartPow R E'_od.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_od v).1 sp, (2 * i + 1)) (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
                        ⟨(I_od u).1 sp, rfl⟩ ⟨(I_od v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                            else if w = v then 0 else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩
                            else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                            else ⟨(I_od w).1 sp, by simp [hw, hv']⟩)))) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B v).1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                    else 0)
                else 0 := by
  intro twoPt P b active' J_max
  let m' := active'.card
  let eAct' : ↥active' ≃ Fin m' := (active'.orderIsoOfFin rfl).toEquiv.symm
  have hmon' : ∀ a c : ↥active', a.1 < c.1 → (eAct' a).1 < (eAct' c).1 :=
    fun a c hac => (active'.orderIsoOfFin rfl).symm.strictMono hac
  let ζ' : Fin m' → K := fun i => ζ (eAct'.symm i).1
  have hζ' : Function.Injective ζ' := fun x y h => eAct'.symm.injective (Subtype.ext (hζ h))
  have hζv : ∀ i : Fin m', ζ' i ≠ ζ v := fun i h => (Finset.mem_erase.mp (eAct'.symm i).2).1 (hζ h)
  have ho_mem' : o_c ∈ active' := Finset.mem_erase.mpr ⟨hvo.symm, ho⟩
  let i_o : Fin m' := eAct' ⟨o_c, ho_mem'⟩
  have hseams_sub' : seams ⊆ active' := fun s hs =>
    Finset.mem_erase.mpr ⟨fun h => hv_seams (h ▸ hs), hseams_sub hs⟩
  let seams' : Finset (Fin m') := Finset.univ.filter fun i => (eAct'.symm i).1 ∈ seams
  have hseams_card : seams'.card = seams.card := by
    refine Finset.card_bij (fun i _ => (eAct'.symm i).1)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h => eAct'.symm.injective (Subtype.ext h))
      (fun s hs => ⟨eAct' ⟨s, hseams_sub' hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs⟩, by simp⟩)
  have hio_nmem : i_o ∉ seams' := by
    simp only [seams', Finset.mem_filter, Finset.mem_univ, true_and, i_o, Equiv.symm_apply_apply]
    exact ho_seams
  obtain ⟨w_res', hw_res'⟩ := part11a_direct_move_m p K e_P e_b m' ζ' hζ' (ζ v) hζv i_o seams' hio_nmem L_cut hL
  let w_res : Fin S → ℤ → K := fun u J => if hu : u ∈ active' then w_res' (eAct' ⟨u, hu⟩) J else 0
  refine ⟨w_res, ?_⟩
  intro R R' E_ev E_od E_B I_ev I_od I_B hsupp hIB_tw
  -- Extract `v` to `Fin.last m'` on all 3 layers!
  have hEv_ext : ∀ sp : Fin R,
      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
        (cauchyVerts (m := fun w => ∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) (fun w => ⟨(I_ev w).1 sp, rfl⟩)) =
      (-1 : K) ^ ((((I_ev v).1 sp).card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_ev w).1 sp).card % 2)) *
      pfaffianList (cauchyPairEntry (Fin.snoc (fun i => (ζ' i) ^ P) ((ζ v) ^ P)))
        (cauchyVerts
          (m := fun x => Fin.lastCases (∑ i ∈ (I_ev v).1 sp, (2 * i + 1))
            (fun i => ∑ j ∈ (I_ev (eAct'.symm i).1).1 sp, (2 * j + 1)) x)
          (fun x => Fin.lastCases
            (motive := fun x => StrictPart (Fin.lastCases (∑ i ∈ (I_ev v).1 sp, (2 * i + 1))
              (fun i => ∑ j ∈ (I_ev (eAct'.symm i).1).1 sp, (2 * j + 1)) x))
            ⟨(I_ev v).1 sp, by simp⟩ (fun i => ⟨(I_ev (eAct'.symm i).1).1 sp, by simp⟩) x)) := fun sp =>
    pfaff_extract_v_last (fun w => (ζ w) ^ P) active v hv eAct' hmon'
      (fun w => ∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) (fun w => ⟨(I_ev w).1 sp, rfl⟩)
      (fun w hw => by
        have htot : ∑ sp' : Fin R, ∑ i ∈ (I_ev w).1 sp', (2 * i + 1) = 0 := (I_ev w).2.trans (hsupp w hw).1
        have hle := Finset.single_le_sum (f := fun sp' => ∑ i ∈ (I_ev w).1 sp', (2 * i + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega)
  have hOd_ext : ∀ sp : Fin R,
      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
        (cauchyVerts (m := fun w => ∑ i ∈ (I_od w).1 sp, (2 * i + 1)) (fun w => ⟨(I_od w).1 sp, rfl⟩)) =
      (-1 : K) ^ ((((I_od v).1 sp).card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_od w).1 sp).card % 2)) *
      pfaffianList (cauchyPairEntry (Fin.snoc (fun i => (ζ' i) ^ b) ((ζ v) ^ b)))
        (cauchyVerts
          (m := fun x => Fin.lastCases (∑ i ∈ (I_od v).1 sp, (2 * i + 1))
            (fun i => ∑ j ∈ (I_od (eAct'.symm i).1).1 sp, (2 * j + 1)) x)
          (fun x => Fin.lastCases
            (motive := fun x => StrictPart (Fin.lastCases (∑ i ∈ (I_od v).1 sp, (2 * i + 1))
              (fun i => ∑ j ∈ (I_od (eAct'.symm i).1).1 sp, (2 * j + 1)) x))
            ⟨(I_od v).1 sp, by simp⟩ (fun i => ⟨(I_od (eAct'.symm i).1).1 sp, by simp⟩) x)) := fun sp =>
    pfaff_extract_v_last (fun w => (ζ w) ^ b) active v hv eAct' hmon'
      (fun w => ∑ i ∈ (I_od w).1 sp, (2 * i + 1)) (fun w => ⟨(I_od w).1 sp, rfl⟩)
      (fun w hw => by
        have htot : ∑ sp' : Fin R, ∑ i ∈ (I_od w).1 sp', (2 * i + 1) = 0 := (I_od w).2.trans (hsupp w hw).2.1
        have hle := Finset.single_le_sum (f := fun sp' => ∑ i ∈ (I_od w).1 sp', (2 * i + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega)
  have hB_ext : ∀ sp' : Fin (2 * R'),
      pfaffianList (cauchyPairEntry ζ)
        (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1)) (fun w => ⟨(I_B w).1 sp', rfl⟩)) =
      (-1 : K) ^ ((((I_B v).1 sp').card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_B w).1 sp').card % 2)) *
      pfaffianList (cauchyPairEntry (Fin.snoc ζ' (ζ v)))
        (cauchyVerts
          (m := fun x => Fin.lastCases (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
            (fun i => ∑ j ∈ (I_B (eAct'.symm i).1).1 sp', (2 * j + 1)) x)
          (fun x => Fin.lastCases
            (motive := fun x => StrictPart (Fin.lastCases (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
              (fun i => ∑ j ∈ (I_B (eAct'.symm i).1).1 sp', (2 * j + 1)) x))
            ⟨(I_B v).1 sp', by simp⟩ (fun i => ⟨(I_B (eAct'.symm i).1).1 sp', by simp⟩) x)) := fun sp' =>
    pfaff_extract_v_last ζ active v hv eAct' hmon'
      (fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1)) (fun w => ⟨(I_B w).1 sp', rfl⟩)
      (fun w hw => by
        have htot : ∑ sp'' : Fin (2 * R'), ∑ i ∈ (I_B w).1 sp'', (2 * i + 1) = 0 := (I_B w).2.trans (hsupp w hw).2.2
        have hle := Finset.single_le_sum (f := fun sp'' => ∑ i ∈ (I_B w).1 sp'', (2 * i + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega)
  simp_rw [hEv_ext, hOd_ext, hB_ext, Finset.prod_mul_distrib]
  -- Cancel twin-paired `B` extract sign to `1`
  have hBsign1 : (∏ sp' : Fin (2 * R'),
      (-1 : K) ^ ((((I_B v).1 sp').card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_B w).1 sp').card % 2))) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    let ePair : Fin R' × Fin 2 ≃ Fin (2 * R') :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
        left_inv := fun ⟨r, c⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun sp => Fin.ext (by dsimp; omega) }
    have hev : (∑ sp' : Fin (2 * R'), (((I_B v).1 sp').card % 2) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_B w).1 sp').card % 2)) % 2 = 0 := by
      rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine (sum_mod2_eq Finset.univ _ (fun _ => 0) fun r _ => ?_).trans (by simp)
      rw [Fin.sum_univ_two]
      have h1 : (((I_B v).1 ⟨2 * r.1, by omega⟩).card % 2) = (((I_B v).1 ⟨2 * r.1 + 1, by omega⟩).card % 2) := by
        rw [finset_card_mod2, finset_card_mod2]; exact hIB_tw v r
      have h2 : (∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_B w).1 ⟨2 * r.1, by omega⟩).card % 2)) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_B w).1 ⟨2 * r.1 + 1, by omega⟩).card % 2) :=
        Finset.sum_congr rfl fun w _ => by rw [finset_card_mod2, finset_card_mod2]; exact hIB_tw w r
      have h0_eq : ePair (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [ePair])
      have h1_eq : ePair (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [ePair])
      rw [h0_eq, h1_eq, h1, h2]; omega
    rw [neg_one_pow_eq_of_mod2 (b := 0) hev, pow_zero]
  rw [hBsign1, one_mul]
  let signExt : K :=
    (∏ sp : Fin R, (-1 : K) ^ ((((I_ev v).1 sp).card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_ev w).1 sp).card % 2))) *
    (∏ sp : Fin R, (-1 : K) ^ ((((I_od v).1 sp).card % 2) * ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_od w).1 sp).card % 2)))
  have hLHS_rearr : ∀ (a b c d e : K), (a * b) * (c * d) * e = (a * c) * (b * d * e) := fun _ _ _ _ _ => by ring
  rw [hLHS_rearr]
  change signExt * _ = _
  rw [hw_res' R R' (fun i => E_ev (eAct'.symm i).1) (fun i => E_od (eAct'.symm i).1) (fun i => E_B (eAct'.symm i).1)
    (E_ev v) (E_od v) (E_B v)
    (fun i => I_ev (eAct'.symm i).1) (I_ev v)
    (fun i => I_od (eAct'.symm i).1) (I_od v)
    (fun i => I_B (eAct'.symm i).1) (I_B v)
    (fun i r => hIB_tw (eAct'.symm i).1 r) (hIB_tw v)]
  rw [Finset.mul_sum]
  -- Reindex `∑ i : Fin m'` onto `∑ u ∈ active'` via `eAct'`!
  refine Finset.sum_bij (fun i _ => (eAct'.symm i).1)
    (fun i _ => (eAct'.symm i).2)
    (fun i₁ _ i₂ _ h => eAct'.symm.injective (Subtype.ext h))
    (fun u hu => ⟨eAct' ⟨u, hu⟩, Finset.mem_univ _, by simp⟩)
    (fun i _ => ?_)
  let u := (eAct'.symm i).1
  have hu_mem : u ∈ active' := (eAct'.symm i).2
  have huv_ne : u ≠ v := (Finset.mem_erase.mp hu_mem).1
  have hJ_eq : (if i = i_o then (seams'.card * (L_cut - 1) : ℤ) else if i ∈ seams' then -(L_cut : ℤ) else -1) = J_max u := by
    dsimp only [J_max, i_o, seams']
    have h1 : i = eAct' ⟨o_c, ho_mem'⟩ ↔ u = o_c :=
      ⟨fun h => by dsimp only [u]; rw [h]; simp, fun h => by apply eAct'.symm.injective; exact Subtype.ext (by simpa [u] using h)⟩
    have h2 : i ∈ Finset.univ.filter (fun j => (eAct'.symm j).1 ∈ seams) ↔ u ∈ seams := by simp [u]
    by_cases ho' : u = o_c
    · rw [if_pos (h1.mpr ho'), if_pos ho', hseams_card]
    · rw [if_neg (mt h1.mp ho'), if_neg ho']
      by_cases hs' : u ∈ seams
      · rw [if_pos (h2.mpr hs'), if_pos hs']
      · rw [if_neg (mt h2.mp hs'), if_neg hs']
  -- Combine `signExt * signU = signH`!
  have hsign_comb :
      signExt * (-1 : K) ^ (∑ sp : Fin R, ∑ j ∈ Finset.univ.filter (fun j : Fin m' => i.1 < j.1),
        (((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2) +
         ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2))) =
      (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ (if u < v then Finset.univ.filter (fun w : Fin S => u < w ∧ w < v)
          else Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u)),
        (((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2) +
         ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2))) := by
    dsimp only [signExt]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]
    refine neg_one_pow_eq_of_mod2 ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_mod2_eq Finset.univ _ _ fun sp _ => ?_
    have hgt_map : ∀ (f : Fin S → ℕ), (∀ w, w ∉ active → f w = 0) →
        (∑ j ∈ Finset.univ.filter (fun j : Fin m' => i.1 < j.1), f (eAct'.symm j).1) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v), f w := by
      intro f hf0
      have hsub : (Finset.univ.filter (fun j : Fin m' => i.1 < j.1)).image (fun j => (eAct'.symm j).1) ⊆
          Finset.univ.filter (fun w : Fin S => u < w ∧ w ≠ v) := by
        intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
        have huw : u < (eAct'.symm j).1 := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · have : i = j := eAct'.symm.injective (Subtype.ext heq.symm); omega
          · have := hmon' (eAct'.symm j) (eAct'.symm i) hlt; simp at this; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, (Finset.mem_erase.mp (eAct'.symm j).2).1⟩
      rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => eAct'.symm.injective (Subtype.ext h))]
      refine Finset.sum_subset hsub fun w hw hnot => ?_
      have hw_cond := (Finset.mem_filter.mp hw).2
      by_cases hact : w ∈ active
      · exfalso; apply hnot
        have hw' : w ∈ active' := Finset.mem_erase.mpr ⟨hw_cond.2, hact⟩
        refine Finset.mem_image.mpr ⟨eAct' ⟨w, hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have hlt := hmon' (eAct'.symm i) ⟨w, hw'⟩ hw_cond.1; simpa using hlt
      · exact hf0 w hact
    have hev_zero : ∀ w, w ∉ active → ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2) = 0 := fun w hw => by
      have htot : ∑ sp' : Fin R, ∑ x ∈ (I_ev w).1 sp', (2 * x + 1) = 0 := (I_ev w).2.trans (hsupp w hw).1
      have hle := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_ev w).1 sp', (2 * x + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
    have hod_zero : ∀ w, w ∉ active → ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2) = 0 := fun w hw => by
      have htot : ∑ sp' : Fin R, ∑ x ∈ (I_od w).1 sp', (2 * x + 1) = 0 := (I_od w).2.trans (hsupp w hw).2.1
      have hle := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_od w).1 sp', (2 * x + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
    have hm1 := hgt_map (fun w => ((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2))
      (fun w hw => by rw [hev_zero w hw, mul_zero])
    have hm2 := hgt_map (fun w => ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2))
      (fun w hw => by rw [hod_zero w hw, mul_zero])
    have hc1 : (((I_ev v).1 sp).card % 2) * (∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_ev w).1 sp).card % 2)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w),
          ((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [finset_card_mod2, finset_card_mod2]
    have hc2 : (((I_od v).1 sp).card % 2) * (∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w), (((I_od w).1 sp).card % 2)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin S => v < w),
          ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [finset_card_mod2, finset_card_mod2]
    have hsplit_j : (∑ j ∈ Finset.univ.filter (fun j : Fin m' => i.1 < j.1),
        (((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2) +
         ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2))) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m' => i.1 < j.1),
          ((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m' => i.1 < j.1),
          ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od (eAct'.symm j).1).1 sp, (2 * x + 1)) % 2)) :=
      Finset.sum_add_distrib
    have hsplit_rhs : (∑ w ∈ (if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
          else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u),
        (((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2) +
         ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2))) =
        (∑ w ∈ (if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
          else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u),
          ((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2)) +
        (∑ w ∈ (if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
          else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u),
          ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2)) :=
      Finset.sum_add_distrib
    rw [hc1, hc2, hsplit_j, hm1, hm2, hsplit_rhs]
    have hs1 := between_symm_diff_mod2 v u huv_ne
      (fun w => ((∑ x ∈ (I_ev v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_ev w).1 sp, (2 * x + 1)) % 2))
    have hs2 := between_symm_diff_mod2 v u huv_ne
      (fun w => ((∑ x ∈ (I_od v).1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_od w).1 sp, (2 * x + 1)) % 2))
    omega
  rw [← mul_assoc, hsign_comb]
  -- Match the inner sum via `hJ_eq` and `pfaff_restrict_active` on `active'`!
  have hinner_eq : ∀ (J1 J2 : ℤ) (hJ : J1 = J2),
      (∑ E'_ev : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J1) / P + 1),
        ∑ E'_od : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J1) / b + 1),
          ∑ E'_B : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J1) + 1),
            if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                  (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J1 ∧
               E'_ev.1 % 2 = (E_ev u + E_ev v) % 2 ∧
               E'_od.1 % 2 = (E_od u + E_od v) % 2 ∧
               E'_B.1 % 2 = (E_B u + E_B v) % 2 then
              w_res' i (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ)) / 2) *
              (∑ F_ev : StrictPartPow R E'_ev.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_ev.1 sp, (2 * x + 1)) (∑ x ∈ (I_ev v).1 sp, (2 * x + 1))
                  (∑ x ∈ (I_ev u).1 sp, (2 * x + 1)) ⟨(I_ev u).1 sp, rfl⟩ ⟨(I_ev v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry (fun j => (ζ' j) ^ P))
                  (cauchyVerts (m := fun j => if j = i then ∑ x ∈ F_ev.1 sp, (2 * x + 1) else ∑ x ∈ (I_ev (eAct'.symm j).1).1 sp, (2 * x + 1))
                    (fun j => if hj : j = i then ⟨F_ev.1 sp, by simp [hj]⟩ else ⟨(I_ev (eAct'.symm j).1).1 sp, by simp [hj]⟩)))) *
              (∑ F_od : StrictPartPow R E'_od.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_od.1 sp, (2 * x + 1)) (∑ x ∈ (I_od v).1 sp, (2 * x + 1))
                  (∑ x ∈ (I_od u).1 sp, (2 * x + 1)) ⟨(I_od u).1 sp, rfl⟩ ⟨(I_od v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry (fun j => (ζ' j) ^ b))
                  (cauchyVerts (m := fun j => if j = i then ∑ x ∈ F_od.1 sp, (2 * x + 1) else ∑ x ∈ (I_od (eAct'.symm j).1).1 sp, (2 * x + 1))
                    (fun j => if hj : j = i then ⟨F_od.1 sp, by simp [hj]⟩ else ⟨(I_od (eAct'.symm j).1).1 sp, by simp [hj]⟩)))) *
              (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                if ∀ r : Fin R', (∑ x ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 = (∑ x ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'), (twoPt (∑ x ∈ F_B.1 sp', (2 * x + 1)) (∑ x ∈ (I_B v).1 sp', (2 * x + 1))
                    (∑ x ∈ (I_B u).1 sp', (2 * x + 1)) ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'), pfaffianList (cauchyPairEntry ζ')
                    (cauchyVerts (m := fun j => if j = i then ∑ x ∈ F_B.1 sp', (2 * x + 1) else ∑ x ∈ (I_B (eAct'.symm j).1).1 sp', (2 * x + 1))
                      (fun j => if hj : j = i then ⟨F_B.1 sp', by simp [hj]⟩ else ⟨(I_B (eAct'.symm j).1).1 sp', by simp [hj]⟩)))
                else 0)
            else 0) =
      (∑ E'_ev : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J2) / P + 1),
        ∑ E'_od : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J2) / b + 1),
          ∑ E'_B : Fin (Int.toNat ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J2) + 1),
            if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                  (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J2 ∧
               E'_ev.1 % 2 = (E_ev u + E_ev v) % 2 ∧
               E'_od.1 % 2 = (E_od u + E_od v) % 2 ∧
               E'_B.1 % 2 = (E_B u + E_B v) % 2 then
              w_res u (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ)) / 2) *
              (∑ F_ev : StrictPartPow R E'_ev.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_ev.1 sp, (2 * x + 1)) (∑ x ∈ (I_ev v).1 sp, (2 * x + 1))
                  (∑ x ∈ (I_ev u).1 sp, (2 * x + 1)) ⟨(I_ev u).1 sp, rfl⟩ ⟨(I_ev v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                  (cauchyVerts (m := fun w => if w = u then ∑ x ∈ F_ev.1 sp, (2 * x + 1) else if w = v then 0 else ∑ x ∈ (I_ev w).1 sp, (2 * x + 1))
                    (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩ else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩ else ⟨(I_ev w).1 sp, by simp [hw, hv']⟩)))) *
              (∑ F_od : StrictPartPow R E'_od.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_od.1 sp, (2 * x + 1)) (∑ x ∈ (I_od v).1 sp, (2 * x + 1))
                  (∑ x ∈ (I_od u).1 sp, (2 * x + 1)) ⟨(I_od u).1 sp, rfl⟩ ⟨(I_od v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                  (cauchyVerts (m := fun w => if w = u then ∑ x ∈ F_od.1 sp, (2 * x + 1) else if w = v then 0 else ∑ x ∈ (I_od w).1 sp, (2 * x + 1))
                    (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩ else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩ else ⟨(I_od w).1 sp, by simp [hw, hv']⟩)))) *
              (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                if ∀ r : Fin R', (∑ x ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 = (∑ x ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'), (twoPt (∑ x ∈ F_B.1 sp', (2 * x + 1)) (∑ x ∈ (I_B v).1 sp', (2 * x + 1))
                    (∑ x ∈ (I_B u).1 sp', (2 * x + 1)) ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'), pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts (m := fun w => if w = u then ∑ x ∈ F_B.1 sp', (2 * x + 1) else if w = v then 0 else ∑ x ∈ (I_B w).1 sp', (2 * x + 1))
                      (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩ else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩ else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                else 0)
            else 0) := by
    intro J1 J2 hJ; subst hJ
    refine Finset.sum_congr rfl fun E'_ev _ => Finset.sum_congr rfl fun E'_od _ => Finset.sum_congr rfl fun E'_B _ => ?_
    split_ifs
    · have hw_eq : w_res u = w_res' i := by
        funext J; dsimp only [w_res]; rw [dif_pos hu_mem]
        have : eAct' ⟨u, hu_mem⟩ = i := by simp [u]
        rw [this]
      rw [hw_eq]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun F_ev _ => congrArg _ (Finset.prod_congr rfl fun sp _ => ?_)
        exact pfaff_restrict_subst_erase (fun w => (ζ w) ^ P) active v eAct' hmon' i R E_ev I_ev
          (fun w hw => (hsupp w hw).1) E'_ev.1 F_ev sp
      · refine Finset.sum_congr rfl fun F_od _ => congrArg _ (Finset.prod_congr rfl fun sp _ => ?_)
        exact pfaff_restrict_subst_erase (fun w => (ζ w) ^ b) active v eAct' hmon' i R E_od I_od
          (fun w hw => (hsupp w hw).2.1) E'_od.1 F_od sp
      · refine Finset.sum_congr rfl fun F_B _ => ?_; split_ifs; swap; rfl
        refine congrArg _ (Finset.prod_congr rfl fun sp' _ => ?_)
        exact pfaff_restrict_subst_erase ζ active v eAct' hmon' i (2 * R') E_B I_B
          (fun w hw => (hsupp w hw).2.2) E'_B.1 F_B sp'
    · rfl
  exact congrArg (_ * ·) (hinner_eq _ _ hJ_eq)

/-! ## Section 4: Parts (11b) & (11c) — Single-species `K(t)`, seam crossing + arrival, and `A_odd` elim -/

private lemma symDiffGt_mod2 {S : ℕ} (e u : Fin S) (f : Fin S → ℕ) :
    ((∑ w ∈ Finset.univ.filter (fun w : Fin S => e < w), f w) +
     (∑ w ∈ Finset.univ.filter (fun w : Fin S => u < w), f w)) % 2 =
    (∑ w ∈ Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e) ∨ (e < w ∧ w ≤ u)), f w) % 2 := by
  rcases lt_trichotomy u e with hue | rfl | heu
  · have hfilt : Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e) ∨ (e < w ∧ w ≤ u)) =
        Finset.univ.filter (fun w : Fin S => u < w ∧ w ≤ e) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨h1, h2⟩); exact h; exact (not_lt_of_ge (le_trans h2 (le_of_lt hue)) h1).elim
      · exact Or.inl
    have hdisj : Disjoint (Finset.univ.filter (fun w : Fin S => u < w ∧ w ≤ e))
        (Finset.univ.filter (fun w : Fin S => e < w)) := Finset.disjoint_left.mpr fun w h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact not_lt_of_ge h1.2 h2
    have hunion : Finset.univ.filter (fun w : Fin S => u < w) =
        Finset.univ.filter (fun w : Fin S => u < w ∧ w ≤ e) ∪
        Finset.univ.filter (fun w : Fin S => e < w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h1; by_cases h2 : w ≤ e; exact Or.inl ⟨h1, h2⟩; exact Or.inr (not_le.mp h2)
      · rintro (⟨h1, _⟩ | h2); exact h1; exact lt_trans hue h2
    rw [hfilt, hunion, Finset.sum_union hdisj]; omega
  · have hemp : Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ u) ∨ (u < w ∧ w ≤ u)) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact not_lt_of_ge h2 h1
    rw [hemp, Finset.sum_empty]; omega
  · have hfilt : Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e) ∨ (e < w ∧ w ≤ u)) =
        Finset.univ.filter (fun w : Fin S => e < w ∧ w ≤ u) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | h); exact (not_lt_of_ge (le_trans h2 (le_of_lt heu)) h1).elim; exact h
      · exact Or.inr
    have hdisj : Disjoint (Finset.univ.filter (fun w : Fin S => e < w ∧ w ≤ u))
        (Finset.univ.filter (fun w : Fin S => u < w)) := Finset.disjoint_left.mpr fun w h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact not_lt_of_ge h1.2 h2
    have hunion : Finset.univ.filter (fun w : Fin S => e < w) =
        Finset.univ.filter (fun w : Fin S => e < w ∧ w ≤ u) ∪
        Finset.univ.filter (fun w : Fin S => u < w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h1; by_cases h2 : w ≤ u; exact Or.inl ⟨h1, h2⟩; exact Or.inr (not_le.mp h2)
      · rintro (⟨h1, _⟩ | h2); exact h1; exact lt_trans heu h2
    rw [hfilt, hunion, Finset.sum_union hdisj]; omega

private lemma single_species_K_arrival_m (K : Type) [Field K] (m : ℕ)
    (t : Fin m → K) (ht : Function.Injective t)
    (e_arr o_c : Fin m) (hne : o_c ≠ e_arr)
    (seams : Finset (Fin m)) (he : e_arr ∈ seams) (ho : o_c ∉ seams)
    (L_A : ℕ) (hL : 1 ≤ L_A) (J_0 : ℕ) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let J_max_arr : Fin m → ℤ := fun u =>
      if u = o_c then (seams.card * (L_A - 1) : ℤ)
      else if u ∈ seams then -(L_A : ℤ) else -1
    ∃ w_arr : Fin m → ℤ → K,
      ∀ (R : ℕ) (E_A : Fin m → ℕ) (M_y : ℕ)
        (I_A : ∀ u : Fin m, StrictPartPow R (E_A u))
        (y : StrictPartPow R M_y),
        let E_old : ℕ := E_A e_arr + M_y + 2 * J_0
        (∑ a : StrictPartPow R E_old,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
              (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        ∑ u : Fin m,
          let symDiff : Finset (Fin m) :=
            Finset.univ.filter fun w : Fin m => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
          let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
            ((∑ i ∈ y.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
          let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
          signK *
          ∑ E'_A : Fin (B_cap + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
               E'_A.1 % 2 = (E_A u + M_y) % 2 then
              w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
              (∑ F_A : StrictPartPow R E'_A.1,
                (∏ sp : Fin R,
                  (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                    ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry t)
                    (cauchyVerts
                      (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                        else ⟨(I_A w).1 sp, by simp [hw]⟩))))
            else 0 := by
  intro twoPt J_max_arr
  let N_o : ℕ := seams.card * (L_A - 1) + 1
  have hcard_pos : 1 ≤ seams.card := Finset.one_le_card.mpr ⟨e_arr, he⟩
  let Q_K : Polynomial K := ∏ s ∈ seams.erase e_arr, (Polynomial.X - Polynomial.C (t s)) ^ (L_A - 1)
  have hQK_deg : Q_K.natDegree = (seams.card - 1) * (L_A - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C (t s)).pow _]
    calc ∑ s ∈ seams.erase e_arr, ((Polynomial.X - Polynomial.C (t s) : Polynomial K) ^ (L_A - 1)).natDegree
        = ∑ _s ∈ seams.erase e_arr, (L_A - 1) := Finset.sum_congr rfl fun s _ => by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = (seams.card - 1) * (L_A - 1) := by simp [Finset.card_erase_of_mem he]
  let D_K : Polynomial K := (Polynomial.X - Polynomial.C (t o_c)) ^ N_o
  have hQK_ev0 : (Q_K.comp (Polynomial.X + Polynomial.C (t e_arr))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun s hs => by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hs).symm (ht h))
  have hDK_ev0 : (D_K.comp (Polynomial.X + Polynomial.C (t e_arr))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    simp only [D_K, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (ht h.symm))
  obtain ⟨invQK, hinvQK⟩ := powerSeries_unit_inv _ hQK_ev0
  obtain ⟨invDK, hinvDK⟩ := powerSeries_unit_inv _ hDK_ev0
  let T_ser : PowerSeries K :=
    ((D_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invQK
  let A_w : Polynomial K :=
    ∑ j ∈ Finset.range (J_0 + L_A), Polynomial.C (PowerSeries.coeff j T_ser) * Polynomial.X ^ j
  have hAw_deg : A_w = 0 ∨ A_w.natDegree ≤ J_0 + L_A - 1 := by
    by_cases h0 : A_w = 0; exact Or.inl h0
    right
    have hlt : A_w.natDegree < J_0 + L_A := natDegree_sum_lt_of_forall_lt _ _ _ (by omega) fun j hj => by
      have hj_lt := Finset.mem_range.mp hj
      have h1 := Polynomial.natDegree_C_mul_le (PowerSeries.coeff j T_ser) (Polynomial.X ^ j)
      rw [Polynomial.natDegree_X_pow] at h1; omega
    omega
  let tail_R : PowerSeries K :=
    PowerSeries.mk fun n => PowerSeries.coeff (n + (J_0 + L_A)) ((A_w : PowerSeries K) - T_ser)
  have hAw_sub : (A_w : PowerSeries K) - T_ser = (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * tail_R := by
    ext n; rw [PowerSeries.coeff_mul]
    by_cases hn : n < J_0 + L_A
    · have hRHS0 : ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 ((PowerSeries.X : PowerSeries K) ^ (J_0 + L_A)) *
            PowerSeries.coeff p.2 tail_R = 0 := Finset.sum_eq_zero fun p hp => by
        have := Finset.mem_antidiagonal.mp hp; rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      rw [hRHS0, map_sub, Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hne'; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne']
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
    · rw [Finset.sum_eq_single (J_0 + L_A, n - (J_0 + L_A))]
      · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, one_mul, tail_R, PowerSeries.coeff_mk]
        have : n - (J_0 + L_A) + (J_0 + L_A) = n := by omega
        rw [this]
      · rintro ⟨a, c⟩ hac hne'; have := Finset.mem_antidiagonal.mp hac
        rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  let B_tail : PowerSeries K :=
    tail_R * ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK
  have hAw_inv :
      (A_w : PowerSeries K) *
        ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK =
      1 + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail := by
    have hAw_eq : (A_w : PowerSeries K) = T_ser + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * tail_R := by
      rw [add_comm]; exact eq_add_of_sub_eq hAw_sub
    rw [hAw_eq, add_mul, add_mul]
    have h1 : T_ser * ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK = 1 := by
      dsimp only [T_ser]
      calc _ = (((D_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK) *
              (((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invQK) := by ring
        _ = 1 := by rw [hinvDK, hinvQK, mul_one]
    rw [h1]; dsimp only [B_tail]; ring
  let numK : Polynomial K := A_w.comp (Polynomial.X - Polynomial.C (t e_arr)) * Q_K
  have hnumK_deg : numK = 0 ∨ numK.natDegree ≤ J_0 + N_o - 1 := by
    by_cases h0 : numK = 0; exact Or.inl h0
    right
    have hAw_ne : A_w ≠ 0 := fun h => h0 (by simp [numK, h])
    have hAw_d := hAw_deg.resolve_left hAw_ne
    have hcomp_d : (A_w.comp (Polynomial.X - Polynomial.C (t e_arr))).natDegree ≤ J_0 + L_A - 1 := by
      have h1 := Polynomial.natDegree_comp_le (p := A_w) (q := Polynomial.X - Polynomial.C (t e_arr))
      rw [Polynomial.natDegree_X_sub_C, mul_one] at h1; omega
    have hmul_d := Polynomial.natDegree_mul_le (p := A_w.comp (Polynomial.X - Polynomial.C (t e_arr))) (q := Q_K)
    have hN_split : (L_A - 1) + (seams.card - 1) * (L_A - 1) = seams.card * (L_A - 1) := by
      calc _ = (1 + (seams.card - 1)) * (L_A - 1) := by ring
        _ = seams.card * (L_A - 1) := by rw [Nat.add_sub_of_le hcard_pos]
    dsimp only [numK, N_o] at hmul_d ⊢; omega
  let denK_u : Fin m → Polynomial K := fun u =>
    if u = e_arr then (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o
    else if u = o_c then (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1)
    else (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1) *
         (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o
  have hdenK_ne0 : ∀ u : Fin m, (denK_u u).eval 0 ≠ 0 := fun u => by
    dsimp only [denK_u]; split_ifs with heu hoc
    · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (by rw [← heu]; exact (ht h).symm))
    · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => heu (ht h))
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr fun h => heu (ht h)))
        (pow_ne_zero _ (sub_ne_zero.mpr fun h => hoc (ht h)))
  choose invDenK hinvDenK using fun u => powerSeries_unit_inv (denK_u u) (hdenK_ne0 u)
  let QK_loc : Fin m → Polynomial K := fun u =>
    if u ∈ seams.erase e_arr then
      ∏ s ∈ (seams.erase e_arr).erase u, (Polynomial.X + Polynomial.C (t u - t s)) ^ (L_A - 1)
    else Q_K.comp (Polynomial.X + Polynomial.C (t u))
  have hQK_comp : ∀ u : Fin m,
      Q_K.comp (Polynomial.X + Polynomial.C (t u)) =
        (if u ∈ seams.erase e_arr then Polynomial.X ^ (L_A - 1) else 1) * QK_loc u := fun u => by
    dsimp only [QK_loc]; by_cases hus : u ∈ seams.erase e_arr
    · rw [if_pos hus, if_pos hus]; dsimp only [Q_K]
      rw [Polynomial.prod_comp, ← Finset.mul_prod_erase _ _ hus]; congr 1
      · rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        congr 1; ring
    · rw [if_neg hus, if_neg hus, one_mul]
  let K_loc : Fin m → PowerSeries K := fun u =>
    if u = e_arr then B_tail
    else (((A_w.comp (Polynomial.X + Polynomial.C (t u - t e_arr)) * QK_loc u : Polynomial K) :
      PowerSeries K) * invDenK u)
  let w_arr : Fin m → ℤ → K := fun u J => - PowerSeries.coeff (Int.toNat (J_max_arr u - J)) (K_loc u)
  refine ⟨w_arr, ?_⟩
  intro R E_A M_y I_A y E_old
  obtain ⟨P_A, hPA_deg, hPA_par, _, hPA_coeff⟩ := single_species_product_laurent_at t ht E_A M_y I_A y
  let π_A : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_A u).1 sp, (2 * i + 1)) + (∑ i ∈ y.1 sp, (2 * i + 1))) / 2
  let δ_A : Fin m → ℕ := fun u => ∑ sp : Fin R, ((∑ i ∈ (I_A u).1 sp, (2 * i + 1)) + (∑ i ∈ y.1 sp, (2 * i + 1))) % 2
  let signAt : Fin m → K := fun u =>
    (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin m => u.1 < w.1),
      ((∑ i ∈ y.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
  let π_all : Fin m → ℕ := fun u => π_A u + (if u = e_arr then J_0 + 1 else 0) + (if u = o_c then N_o else 0)
  let P_tot : Polynomial K := numK * P_A
  have hπ_sum : ∑ u : Fin m, π_all u = (J_0 + 1) + N_o + ∑ u : Fin m, π_A u := by
    simp only [π_all, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin m, (if u = e_arr then J_0 + 1 else 0) = J_0 + 1 := by simp
    have h2 : ∑ u : Fin m, (if u = o_c then N_o else 0) = N_o := by simp
    rw [h1, h2]; ring
  have hPtot_deg : P_tot = 0 ∨ P_tot.natDegree + 2 ≤ ∑ u : Fin m, π_all u := by
    by_cases h0 : P_tot = 0; exact Or.inl h0
    right
    have h1 := hnumK_deg.resolve_left (fun h => h0 (by simp [P_tot, h]))
    have h2 : P_A.natDegree ≤ ∑ u : Fin m, π_A u := hPA_deg.resolve_left (fun h => h0 (by simp [P_tot, h]))
    have h3 := Polynomial.natDegree_mul_le (p := numK) (q := P_A)
    have hN_pos : 1 ≤ N_o := by dsimp only [N_o]; omega
    dsimp only [P_tot] at h3 ⊢; omega
  have hD_ne0 : ∀ u : Fin m,
      (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) : Polynomial K).eval 0 ≠ 0 := fun u => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
  choose invD_all hinvD_all using fun u => powerSeries_unit_inv _ (hD_ne0 u)
  have hres0 := residue_sum_eq_zero t ht π_all P_tot hPtot_deg invD_all hinvD_all
  have hDA_ne0 : ∀ u : Fin m,
      (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) : Polynomial K).eval 0 ≠ 0 := fun u => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
  choose invDA hinvDA using fun u => powerSeries_unit_inv _ (hDA_ne0 u)
  let S_A : Fin m → PowerSeries K := fun u =>
    ((P_A.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invDA u
  have hinv_u : ∀ u : Fin m, invD_all u = invDenK u * invDA u := fun u => by
    apply powerSeries_inv_unique (hinvD_all u)
    have hpoly_eq :
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) : Polynomial K) =
        denK_u u * ∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) := by
      have hterm : ∀ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) =
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = e_arr then J_0 + 1 else 0) *
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = o_c then N_o else 0) *
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) := fun v _ => by
        dsimp only [π_all]; rw [pow_add, pow_add]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hf1 : ∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = e_arr then J_0 + 1 else 0) =
          if u = e_arr then 1 else (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1) := by
        by_cases hu : u = e_arr
        · rw [if_pos hu]; exact Finset.prod_eq_one fun v hv => by simp [show v ≠ e_arr from hu ▸ Finset.ne_of_mem_erase hv]
        · rw [if_neg hu, Finset.prod_eq_single e_arr]
          · simp
          · intro v _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ _⟩)).elim
      have hf2 : ∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = o_c then N_o else 0) =
          if u = o_c then 1 else (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o := by
        by_cases hu : u = o_c
        · rw [if_pos hu]; exact Finset.prod_eq_one fun v hv => by simp [show v ≠ o_c from hu ▸ Finset.ne_of_mem_erase hv]
        · rw [if_neg hu, Finset.prod_eq_single o_c]
          · simp
          · intro v _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ _⟩)).elim
      rw [hf1, hf2]; dsimp only [denK_u]
      by_cases hue : u = e_arr
      · have huo : u ≠ o_c := hue ▸ hne.symm
        rw [if_pos hue, if_neg huo, if_pos hue, one_mul]
      · by_cases huo : u = o_c
        · rw [if_neg hue, if_pos huo, if_neg hue, if_pos huo, mul_one]
        · rw [if_neg hue, if_neg huo, if_neg hue, if_neg huo]
    rw [hpoly_eq, Polynomial.coe_mul]
    calc _ = ((denK_u u : PowerSeries K) * invDenK u) *
            (((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) : Polynomial K) :
              PowerSeries K) * invDA u) := by ring
      _ = 1 := by rw [hinvDenK u, hinvDA u, mul_one]
  -- Relate `coeff (π_A e_arr + J_0) (S_A e_arr)` to `signAt e_arr * LHS`
  have hLHS_eq_coeff :
      signAt e_arr *
      (∑ a : StrictPartPow R E_old,
        (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
          (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
          (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
      PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) := by
    have hEold_eq : 2 * (π_A e_arr + J_0) + δ_A e_arr = E_old := by
      have h1 : 2 * π_A e_arr + δ_A e_arr = E_A e_arr + M_y := hPA_par e_arr
      dsimp only [E_old]; omega
    have hc := hPA_coeff e_arr (invDA e_arr) (hinvDA e_arr) (π_A e_arr + J_0)
    dsimp only [S_A]; rw [hc]
    have hcast : ∀ (d : ℕ) (hd : d = E_old),
        signAt e_arr *
        (∑ a : StrictPartPow R E_old,
          (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
            (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
            (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        signAt e_arr *
        (∑ F : StrictPartPow R d,
          (∏ sp : Fin R, (twoPt (∑ i ∈ F.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
            (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
            (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ F.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e_arr then ⟨F.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) := by
      intro d hd; subst hd; rfl
    exact hcast (2 * (π_A e_arr + J_0) + δ_A e_arr) hEold_eq
  -- For every `u : Fin m`, relate `Res_u` to `(if u = e_arr then coeff(S_A e_arr) else 0) - signAt u * (RHS_u)`!
  have hterm_u : ∀ u : Fin m,
      (if π_all u = 0 then (0 : K)
       else PowerSeries.coeff (π_all u - 1)
         (((P_tot.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_all u)) =
      (if u = e_arr then PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) else 0) -
      signAt u *
      (let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
       ∑ E'_A : Fin (B_cap + 1),
         if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + M_y) % 2 then
           w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
           (∑ F_A : StrictPartPow R E'_A.1,
             (∏ sp : Fin R, (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
               (∑ i ∈ (I_A u).1 sp, (2 * i + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
             (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
               (cauchyVerts (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                 (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
         else 0) := by
    intro u
    let M_int : ℤ := (π_A u : ℤ) + J_max_arr u
    have hE_rel : (E_A u + M_y : ℤ) + 2 * J_max_arr u = 2 * M_int + (δ_A u : ℤ) := by
      have h1 : 2 * π_A u + δ_A u = E_A u + M_y := hPA_par u
      dsimp only [M_int]; omega
    have hRHS_eq :
        signAt u *
        (let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
         ∑ E'_A : Fin (B_cap + 1),
           if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + M_y) % 2 then
             w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
             (∑ F_A : StrictPartPow R E'_A.1,
               (∏ sp : Fin R, (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                 (∑ i ∈ (I_A u).1 sp, (2 * i + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
               (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                 (cauchyVerts (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                   (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
           else 0) =
        if M_int < 0 then 0 else - PowerSeries.coeff (Int.toNat M_int) (K_loc u * S_A u) := by
      by_cases hMn : M_int < 0
      · rw [if_pos hMn, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun E'_A _ => ?_
        split_ifs with hcond
        · have hlt : E'_A.1 < δ_A u := by omega
          rw [single_species_sum_zero_of_bad t E_A M_y I_A y u E'_A.1 (Or.inl hlt), mul_zero]
        · rfl
      · rw [if_neg hMn]
        have hMnn : 0 ≤ M_int := by omega
        let M_nat : ℕ := Int.toNat M_int
        have hM_eq : (M_nat : ℤ) = M_int := Int.toNat_of_nonneg hMnn
        have hE_nat : (E_A u + M_y : ℤ) + 2 * J_max_arr u = 2 * (M_nat : ℤ) + (δ_A u : ℤ) := by rw [hE_rel, hM_eq]
        let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
        have hBcap : B_cap = 2 * M_nat + δ_A u := by
          have : (B_cap : ℤ) = (2 * M_nat + δ_A u : ℕ) := by
            dsimp only [B_cap]; rw [hE_nat, Int.toNat_of_nonneg (by positivity)]; push_cast; ring
          exact_mod_cast this
        let emb : Fin (M_nat + 1) ↪ Fin (B_cap + 1) :=
          ⟨fun kA => ⟨2 * kA.1 + δ_A u, by have := kA.2; rw [hBcap]; omega⟩,
           fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hemb_val : ∀ kA, (emb kA).1 = 2 * kA.1 + δ_A u := fun _ => rfl
        rw [PowerSeries.coeff_mul, ← Finset.sum_neg_distrib,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => -(PowerSeries.coeff a (K_loc u) * PowerSeries.coeff c (S_A u)))]
        have hrefl : (∑ x ∈ Finset.range (M_nat + 1), -(PowerSeries.coeff x (K_loc u) * PowerSeries.coeff (M_nat - x) (S_A u))) =
            ∑ kA : Fin (M_nat + 1), (- PowerSeries.coeff (M_nat - kA.1) (K_loc u)) * PowerSeries.coeff kA.1 (S_A u) := by
          rw [Fin.sum_univ_eq_sum_range (fun kA => (- PowerSeries.coeff (M_nat - kA) (K_loc u)) * PowerSeries.coeff kA (S_A u)),
              ← Finset.sum_range_reflect (fun x => -(PowerSeries.coeff x (K_loc u) * PowerSeries.coeff (M_nat - x) (S_A u))) (M_nat + 1)]
          refine Finset.sum_congr rfl fun kA hk => ?_
          have hk_le : kA ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : M_nat + 1 - 1 - kA = M_nat - kA := by omega
          have h2 : M_nat - (M_nat - kA) = kA := by omega
          rw [h1, h2]; ring
        rw [hrefl, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun kA _ => ?_
          have hcond : ((emb kA).1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧ (emb kA).1 % 2 = (E_A u + M_y) % 2 := by
            have hk := kA.2; have hp := hPA_par u; rw [hemb_val]; omega
          rw [mul_ite, mul_zero, if_pos hcond]
          have hJ_idx : Int.toNat (J_max_arr u - (((emb kA).1 : ℤ) - (E_A u + M_y : ℤ)) / 2) = M_nat - kA.1 := by
            have h1 : (E_A u + M_y : ℤ) = 2 * (π_A u : ℤ) + (δ_A u : ℤ) := by exact_mod_cast (hPA_par u).symm
            have hdiff : ((emb kA).1 : ℤ) - (E_A u + M_y : ℤ) = 2 * ((kA.1 : ℤ) - (π_A u : ℤ)) := by
              rw [hemb_val, h1]; push_cast; ring
            rw [hdiff, Int.mul_ediv_cancel_left _ (by norm_num)]
            have hsub : J_max_arr u - ((kA.1 : ℤ) - (π_A u : ℤ)) = ((M_nat - kA.1 : ℕ) : ℤ) := by omega
            rw [hsub]; exact Int.toNat_natCast _
          dsimp only [w_arr]; rw [hJ_idx, hemb_val]
          have hc := hPA_coeff u (invDA u) (hinvDA u) kA.1
          change _ = (- PowerSeries.coeff (M_nat - kA.1) (K_loc u)) * PowerSeries.coeff kA.1 (S_A u)
          dsimp only [S_A]; rw [hc]; dsimp only [signAt]; ring
        · intro E'_A _ hnot
          rw [mul_ite, mul_zero]
          by_cases hcond : ((E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + M_y) % 2)
          · rw [if_pos hcond]
            have hbad : E'_A.1 < δ_A u ∨ E'_A.1 % 2 ≠ δ_A u % 2 := by
              by_contra hok; push Not at hok
              have hle := le_trans hcond.1 (le_of_eq hE_nat)
              apply hnot
              exact Finset.mem_map.mpr ⟨⟨(E'_A.1 - δ_A u) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩
            rw [single_species_sum_zero_of_bad t E_A M_y I_A y u E'_A.1 hbad, mul_zero, mul_zero]
          · rw [if_neg hcond]
    rw [hRHS_eq]
    by_cases hue : u = e_arr
    · subst hue
      have huo : u ≠ o_c := hne.symm
      have hπ_val : π_all u = π_A u + (J_0 + 1) := by simp [π_all, huo]
      have hπ_pos : π_all u ≠ 0 := by omega
      rw [if_neg hπ_pos, if_pos rfl]
      have hcomp_prod :
          (((P_tot.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_all u) =
          (1 + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail) * S_A u := by
        rw [hinv_u u]; dsimp only [P_tot, numK]
        rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc]
        have hsub : (Polynomial.X - Polynomial.C (t u)).comp (Polynomial.X + Polynomial.C (t u)) = Polynomial.X := by
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; simp
        rw [hsub, Polynomial.comp_X, Polynomial.coe_mul, Polynomial.coe_mul]
        have hinv_dk : invDenK u = invDK := by
          apply powerSeries_inv_unique (hinvDenK u)
          have hden_eq : denK_u u = D_K.comp (Polynomial.X + Polynomial.C (t u)) := by
            dsimp only [denK_u, D_K]; rw [if_pos rfl, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
            congr 1; rw [map_sub]; ring
          rw [hden_eq]; exact hinvDK
        rw [hinv_dk, ← hAw_inv]; dsimp only [S_A]; ring
      rw [hcomp_prod, add_mul, one_mul, map_add]
      have hidx : π_all u - 1 = π_A u + J_0 := by omega
      rw [hidx]
      have hJmax_e : J_max_arr u = -(L_A : ℤ) := by simp [J_max_arr, huo, he]
      have hKloc_e : K_loc u = B_tail := by simp [K_loc]
      rw [hKloc_e]
      by_cases hMn : M_int < 0
      · rw [if_pos hMn, sub_zero]
        have hlt : π_A u + J_0 < J_0 + L_A := by dsimp only [M_int] at hMn; rw [hJmax_e] at hMn; omega
        have hz : PowerSeries.coeff (π_A u + J_0) ((PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail * S_A u) = 0 := by
          rw [mul_assoc, PowerSeries.coeff_mul]
          exact Finset.sum_eq_zero fun x hx => by
            have := Finset.mem_antidiagonal.mp hx; rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
        rw [hz, add_zero]
      · rw [if_neg hMn, sub_neg_eq_add]
        have hidx2 : π_A u + J_0 = (J_0 + L_A) + Int.toNat M_int := by
          dsimp only [M_int]; rw [hJmax_e]; omega
        congr 1
        rw [mul_assoc, hidx2, PowerSeries.coeff_mul, Finset.sum_eq_single (J_0 + L_A, Int.toNat M_int)]
        · simp
        · rintro ⟨a, c⟩ hac hne'; have := Finset.mem_antidiagonal.mp hac
          rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    · rw [if_neg hue, zero_sub]
      have hcomp_prod :
          (((P_tot.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_all u) =
          (if u ∈ seams.erase e_arr then (PowerSeries.X : PowerSeries K) ^ (L_A - 1) else 1) * (K_loc u * S_A u) := by
        rw [hinv_u u]; dsimp only [P_tot, numK, K_loc]; rw [if_neg hue]
        rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc, hQK_comp u]
        have hsub : (Polynomial.X - Polynomial.C (t e_arr)).comp (Polynomial.X + Polynomial.C (t u)) =
            Polynomial.X + Polynomial.C (t u - t e_arr) := by
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]; ring
        rw [hsub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul]
        have hif_coe : (((if u ∈ seams.erase e_arr then Polynomial.X ^ (L_A - 1) else (1 : Polynomial K)) : Polynomial K) :
            PowerSeries K) = if u ∈ seams.erase e_arr then (PowerSeries.X : PowerSeries K) ^ (L_A - 1) else 1 := by
          split_ifs <;> simp
        rw [hif_coe, Polynomial.coe_mul]; dsimp only [S_A]; ring
      by_cases hMn : M_int < 0
      · rw [if_pos hMn, neg_zero]
        by_cases hπ0 : π_all u = 0; simp [hπ0]
        rw [if_neg hπ0, hcomp_prod]
        have hus : u ∈ seams.erase e_arr := by
          by_contra hns; have hu_ns : u ∉ seams := fun h => hns (Finset.mem_erase.mpr ⟨hue, h⟩)
          dsimp only [M_int, J_max_arr] at hMn; dsimp only [π_all] at hπ0
          by_cases hoc : u = o_c
          · rw [if_pos hoc] at hMn
            have h0 : (0 : ℤ) ≤ (seams.card : ℤ) * ((L_A : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by omega)
            omega
          · rw [if_neg hoc, if_neg hu_ns] at hMn
            simp only [if_neg hue, if_neg hoc, add_zero] at hπ0; omega
        have hu_noc : u ≠ o_c := fun h => ho (h ▸ (Finset.mem_erase.mp hus).2)
        have hlt_L : π_all u - 1 < L_A - 1 := by
          dsimp only [M_int, J_max_arr, π_all] at hMn hπ0 ⊢
          simp only [if_neg hue, if_neg hu_noc, if_pos (Finset.mem_erase.mp hus).2, add_zero] at hMn hπ0 ⊢; omega
        rw [if_pos hus, PowerSeries.coeff_mul]
        exact Finset.sum_eq_zero fun x hx => by
          have := Finset.mem_antidiagonal.mp hx; rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      · rw [if_neg hMn, neg_neg]
        have hπ_pos : π_all u ≠ 0 := by
          dsimp only [π_all, M_int, J_max_arr, N_o] at hMn ⊢
          by_cases hoc : u = o_c
          · simp [hoc]
          · simp only [if_neg hue, if_neg hoc, add_zero] at hMn ⊢
            split_ifs at hMn <;> omega
        rw [if_neg hπ_pos, hcomp_prod]
        by_cases hus : u ∈ seams.erase e_arr
        · have hu_noc : u ≠ o_c := fun h => ho (h ▸ (Finset.mem_erase.mp hus).2)
          have hidx : π_all u - 1 = (L_A - 1) + Int.toNat M_int := by
            dsimp only [π_all, M_int, J_max_arr] at hMn ⊢
            simp only [if_neg hue, if_neg hu_noc, if_pos (Finset.mem_erase.mp hus).2, add_zero] at hMn ⊢; omega
          rw [if_pos hus, hidx, PowerSeries.coeff_mul, Finset.sum_eq_single (L_A - 1, Int.toNat M_int)]
          · simp
          · rintro ⟨a, c⟩ hac hne'; have := Finset.mem_antidiagonal.mp hac
            rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
          · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
        · have hu_ns : u ∉ seams := fun h => hus (Finset.mem_erase.mpr ⟨hue, h⟩)
          have hidx : π_all u - 1 = Int.toNat M_int := by
            dsimp only [π_all, M_int, J_max_arr, N_o] at hMn ⊢
            by_cases hoc : u = o_c
            · rw [if_neg hue, if_pos hoc, add_zero, ← Nat.add_assoc, Nat.add_sub_cancel]
              rw [if_pos hoc]
              have hZ : ((π_A u + seams.card * (L_A - 1) : ℕ) : ℤ) =
                  (Int.toNat ((π_A u : ℤ) + (seams.card : ℤ) * ((L_A : ℤ) - 1)) : ℤ) := by
                have h0 : (0 : ℤ) ≤ (seams.card : ℤ) * ((L_A : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by omega)
                rw [Int.toNat_of_nonneg (by linarith)]
                push_cast; rw [Nat.cast_sub hL]; push_cast; ring
              exact_mod_cast hZ
            · rw [if_neg hoc, if_neg hu_ns] at hMn
              rw [if_neg hue, if_neg hoc, if_neg hoc, if_neg hu_ns]
              omega
          rw [if_neg hus, one_mul, hidx]
  simp_rw [hterm_u] at hres0
  rw [Finset.sum_sub_distrib] at hres0
  have hsum_ite : ∑ u : Fin m, (if u = e_arr then PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) else 0) =
      PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) := by simp
  rw [hsum_ite, ← hLHS_eq_coeff] at hres0
  have heq_signed := sub_eq_zero.mp hres0
  -- Multiply both sides by `signAt e_arr` (`signAt e_arr * signAt e_arr = 1`)!
  have hsq : signAt e_arr * signAt e_arr = 1 := by
    dsimp only [signAt]; rw [← pow_add, neg_one_pow_eq_of_mod2 (b := 0) (by omega), pow_zero]
  have hmul := congrArg (signAt e_arr * ·) heq_signed
  rw [← mul_assoc, hsq, one_mul, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc]; congr 1
  dsimp only [signAt]; rw [← pow_add]
  refine neg_one_pow_eq_of_mod2 ?_
  rw [← Finset.sum_add_distrib]
  refine sum_mod2_eq Finset.univ _ _ fun sp _ => ?_
  exact symDiffGt_mod2 e_arr u (fun w => ((∑ i ∈ y.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))

private lemma part11b_seam_cross_and_arrive (K : Type) [Field K] (S : ℕ)
    (t : Fin S → K) (ht : Function.Injective t)
    (active : Finset (Fin S)) (e_arr o_c : Fin S)
    (he : e_arr ∈ active) (ho : o_c ∈ active) (hne : o_c ≠ e_arr)
    (seams : Finset (Fin S)) (hseams_sub : seams ⊆ active)
    (he_s : e_arr ∈ seams) (ho_s : o_c ∉ seams)
    (L_A : ℕ) (hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (hle : E_new + M_w ≤ E_old) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    let J_max_arr : Fin S → ℤ := fun u =>
      if u = o_c then (seams.card * (L_A - 1) : ℤ)
      else if u ∈ seams then -(L_A : ℤ) else -1
    ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
      ∀ (R : ℕ) (E_A : Fin S → ℕ)
        (I_A : ∀ u : Fin S, StrictPartPow R (E_A u))
        (w_A : StrictPartPow R M_w),
        E_A e_arr = E_new →
        (∀ u : Fin S, u ∉ active → E_A u = 0) →
        (∑ a : StrictPartPow R E_old,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ a.1 sp, (2 * i + 1))
              ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        (∏ sp : Fin R, (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
        ∑ j : Fin (M_w + 1),
          if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
            ∑ u ∈ active,
              let symDiff : Finset (Fin S) :=
                Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
              let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
              let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
              signK *
              ∑ E'_A : Fin (B_cap + 1),
                if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                   E'_A.1 % 2 = (E_A u + j.1) % 2 then
                  w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                  (∑ y : StrictPartPow R j.1,
                    if ∀ sp : Fin R,
                        (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                      (∏ sp : Fin R,
                        (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                          ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                      (∑ F_A : StrictPartPow R E'_A.1,
                        (∏ sp : Fin R,
                          (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                            (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                            ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                        (∏ sp : Fin R,
                          pfaffianList (cauchyPairEntry t)
                            (cauchyVerts
                              (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                              (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                else ⟨(I_A w).1 sp, by simp [hw]⟩))))
                    else 0)
                else 0
          else 0 := by
  intro twoPt seamShiftZ J_max_arr
  let eAct : ↥active ≃ Fin active.card := (active.orderIsoOfFin rfl).toEquiv.symm
  have hmon : ∀ a c : ↥active, a.1 < c.1 → (eAct a).1 < (eAct c).1 :=
    fun a c hac => (active.orderIsoOfFin rfl).symm.strictMono hac
  let t' : Fin active.card → K := fun i => t (eAct.symm i).1
  have ht' : Function.Injective t' := fun x y h => eAct.symm.injective (Subtype.ext (ht h))
  let i_e : Fin active.card := eAct ⟨e_arr, he⟩
  let i_o : Fin active.card := eAct ⟨o_c, ho⟩
  have hio_ne : i_o ≠ i_e := fun h => hne (congrArg Subtype.val (eAct.injective h))
  let seams' : Finset (Fin active.card) := Finset.univ.filter fun i => (eAct.symm i).1 ∈ seams
  have hseams_card : seams'.card = seams.card := Finset.card_bij (fun i _ => (eAct.symm i).1)
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => eAct.symm.injective (Subtype.ext h))
    (fun s hs => ⟨eAct ⟨s, hseams_sub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs⟩, by simp⟩)
  have hie_mem : i_e ∈ seams' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i_e] using he_s⟩
  have hio_nmem : i_o ∉ seams' := by simp [seams', i_o, ho_s]
  choose w_arr' hw_arr' using fun j : Fin (M_w + 1) =>
    single_species_K_arrival_m K active.card t' ht' i_e i_o hio_ne seams' hie_mem hio_nmem L_A hL ((E_old - E_new - j.1) / 2)
  let w_arr : Fin (M_w + 1) → Fin S → ℤ → K := fun j u J =>
    if hu : u ∈ active then w_arr' j (eAct ⟨u, hu⟩) J else 0
  refine ⟨w_arr, ?_⟩
  intro R E_A I_A w_A hEe hsupp
  -- Step 1: Seam transposition + per-species parity restriction on `y`
  have htransp : ∀ a : StrictPartPow R E_old,
      (∏ sp : Fin R,
        (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) (∑ i ∈ w_A.1 sp, (2 * i + 1))
          (∑ i ∈ a.1 sp, (2 * i + 1)) ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) =
      (∏ sp : Fin R, (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
      ∑ j : Fin (M_w + 1),
        if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
          ∑ y : StrictPartPow R j.1,
            if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
              (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K))
            else 0
        else 0 := by
    intro a
    by_cases hpar_a : ∀ sp : Fin R,
        ((∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) + (∑ i ∈ w_A.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1))) % 2 = 0
    · have h1 := congrArg (Int.castRingHom K)
        ((Classical.choose_spec local_conc_step1.1).2 R E_old (E_A e_arr) M_w a w_A (I_A e_arr))
      simp only [map_mul, map_prod, map_sum, map_pow, Int.coe_castRingHom] at h1
      rw [h1]
      apply congrArg ((∏ sp : Fin R, (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdrop_y : (∑ y : StrictPartPow R j.1,
          (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
            ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K))) =
          ∑ y : StrictPartPow R j.1,
            if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
              (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K))
            else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with hp
        · rfl
        · push Not at hp; obtain ⟨sp, hsp⟩ := hp
          have hodd : ((∑ i ∈ a.1 sp, (2 * i + 1)) + (∑ i ∈ y.1 sp, (2 * i + 1)) + (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))) % 2 = 1 := by
            have := hpar_a sp; omega
          have hz := local_conc_step3.2.1 _ _ _ ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ hodd
          rw [mul_eq_zero]; right
          exact Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [twoPt]; rw [hz]; simp)
      rw [hdrop_y]
      split_ifs with hj
      · rfl
      · refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hp
        · exfalso; apply hj
          have hj_mod : j.1 % 2 = M_w % 2 := by
            calc j.1 % 2 = (∑ sp : Fin R, ∑ i ∈ y.1 sp, (2 * i + 1)) % 2 := by rw [y.2]
              _ = (∑ sp : Fin R, ∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 := sum_mod2_eq Finset.univ _ _ fun sp _ => hp sp
              _ = M_w % 2 := by rw [w_A.2]
          have ha_mod : (E_old + E_new + M_w) % 2 = 0 := by
            have hsum := sum_mod2_eq Finset.univ
              (fun sp => (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) + (∑ i ∈ w_A.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1)))
              (fun _ => 0) (fun sp _ => by simpa using hpar_a sp)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const_zero, Nat.zero_mod,
                (I_A e_arr).2, w_A.2, a.2, hEe] at hsum; omega
          exact ⟨by omega, hj_mod⟩
        · rfl
    · push Not at hpar_a; obtain ⟨sp, hsp⟩ := hpar_a
      have hodd : ((∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1)) + (∑ i ∈ w_A.1 sp, (2 * i + 1)) + (∑ i ∈ a.1 sp, (2 * i + 1))) % 2 = 1 := by omega
      have hzL := local_conc_step3.2.1 _ _ _ ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ hodd
      rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [twoPt]; rw [hzL]; simp)]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs; swap; rfl
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hp; swap; rfl
      have hodd' : ((∑ i ∈ a.1 sp, (2 * i + 1)) + (∑ i ∈ y.1 sp, (2 * i + 1)) + (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))) % 2 = 1 := by
        have := hp sp; omega
      have hzR := local_conc_step3.2.1 _ _ _ ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ hodd'
      rw [mul_eq_zero]; right
      exact Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [twoPt]; rw [hzR]; simp)
  simp_rw [htransp]
  -- Swap `∑ a` inside `∑ j` and `∑ y`, then apply `hw_arr' j`!
  have hswap :
      (∑ a : StrictPartPow R E_old,
        ((∏ sp : Fin R, (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
        ∑ j : Fin (M_w + 1),
          if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
            ∑ y : StrictPartPow R j.1,
              if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K))
              else 0
          else 0) *
        (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
          (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
            (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
      (∏ sp : Fin R, (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
      ∑ j : Fin (M_w + 1),
        if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
          ∑ y : StrictPartPow R j.1,
            if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
              (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
              (∑ a : StrictPartPow R E_old,
                (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                  (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
            else 0
        else 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2
    · simp only [if_pos hj, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2
      · simp only [if_pos hy, mul_assoc, ← Finset.mul_sum]
      · simp [hy]
    · simp [hj]
  rw [hswap]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2
  · rw [if_pos hj, if_pos hj]
    have hEold_eq : E_A (eAct.symm i_e).1 + j.1 + 2 * ((E_old - E_new - j.1) / 2) = E_old := by
      have : (eAct.symm i_e).1 = e_arr := by simp [i_e]
      rw [this, hEe]; have := j.2; omega
    -- Apply `hw_arr' j` for every parity-matching `y`!
    have hy_step : ∀ y : StrictPartPow R j.1,
        (∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) →
        (∑ a : StrictPartPow R E_old,
          (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
            ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
            (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        ∑ u ∈ active,
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
          let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
            ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
          let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
          signK *
          ∑ E'_A : Fin (B_cap + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + j.1) % 2 then
              w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
              (∑ F_A : StrictPartPow R E'_A.1,
                (∏ sp : Fin R, (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                  (∑ i ∈ (I_A u).1 sp, (2 * i + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                  (cauchyVerts (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
            else 0 := by
      intro y hy_par
      have hK := hw_arr' j R (fun i => E_A (eAct.symm i).1) j.1 (fun i => I_A (eAct.symm i).1) y
      have hLHS_r : (∑ a : StrictPartPow R E_old,
          (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
            ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
            (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
          ∑ a : StrictPartPow R (E_A (eAct.symm i_e).1 + j.1 + 2 * ((E_old - E_new - j.1) / 2)),
            (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A (eAct.symm i_e).1).1 sp, (2 * i + 1))
              ⟨(I_A (eAct.symm i_e).1).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R, pfaffianList (cauchyPairEntry t')
              (cauchyVerts (m := fun i => if i = i_e then ∑ x ∈ a.1 sp, (2 * x + 1) else ∑ x ∈ (I_A (eAct.symm i).1).1 sp, (2 * x + 1))
                (fun i => if hi : i = i_e then ⟨a.1 sp, by simp [hi]⟩ else ⟨(I_A (eAct.symm i).1).1 sp, by simp [hi]⟩))) := by
        have hcast : ∀ (d : ℕ) (hd : d = E_old),
            (∑ a : StrictPartPow R E_old,
              (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
            ∑ a : StrictPartPow R d,
              (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A (eAct.symm i_e).1).1 sp, (2 * i + 1))
                ⟨(I_A (eAct.symm i_e).1).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, pfaffianList (cauchyPairEntry t')
                (cauchyVerts (m := fun i => if i = i_e then ∑ x ∈ a.1 sp, (2 * x + 1) else ∑ x ∈ (I_A (eAct.symm i).1).1 sp, (2 * x + 1))
                  (fun i => if hi : i = i_e then ⟨a.1 sp, by simp [hi]⟩ else ⟨(I_A (eAct.symm i).1).1 sp, by simp [hi]⟩))) := by
          intro d hd; subst hd
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          · refine Finset.prod_congr rfl fun sp _ => ?_
            have hre : (eAct.symm i_e).1 = e_arr := by simp [i_e]
            generalize (eAct.symm i_e).1 = w at hre ⊢
            subst hre; rfl
          · refine Finset.prod_congr rfl fun sp _ => ?_
            refine (pfaff_restrict_active t active eAct _ _ (fun w hw => ?_) hmon).trans ?_
            · have hne_e : w ≠ e_arr := fun h => hw (h ▸ he)
              rw [if_neg hne_e]
              have htot : ∑ sp' : Fin R, ∑ x ∈ (I_A w).1 sp', (2 * x + 1) = 0 := (I_A w).2.trans (hsupp w hw)
              have := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_A w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
            · congr 1; unfold cauchyVerts; congr 1; funext i; dsimp only
              have hiff : (eAct.symm i).1 = e_arr ↔ i = i_e := ⟨fun h => by dsimp [i_e]; exact eAct.symm.injective (Subtype.ext (by simpa using h)), fun h => by rw [h]; simp [i_e]⟩
              by_cases hi : i = i_e
              · subst hi; rw [dif_pos (by simp [i_e]), dif_pos rfl]
              · rw [dif_neg (mt hiff.mp hi), dif_neg hi]
        exact hcast _ hEold_eq
      rw [hLHS_r, hK]
      refine Finset.sum_bij (fun i _ => (eAct.symm i).1) (fun i _ => (eAct.symm i).2)
        (fun _ _ _ _ h => eAct.symm.injective (Subtype.ext h))
        (fun u hu => ⟨eAct ⟨u, hu⟩, Finset.mem_univ _, by simp⟩) (fun i _ => ?_)
      let u := (eAct.symm i).1
      have hu_mem : u ∈ active := (eAct.symm i).2
      have hJ_eq : (if i = i_o then (seams'.card * (L_A - 1) : ℤ) else if i ∈ seams' then -(L_A : ℤ) else -1) = J_max_arr u := by
        dsimp only [J_max_arr, i_o, seams']
        have h1 : i = eAct ⟨o_c, ho⟩ ↔ u = o_c := ⟨fun h => by dsimp [u]; rw [h]; simp, fun h => eAct.symm.injective (Subtype.ext (by simpa [u] using h))⟩
        have h2 : i ∈ Finset.univ.filter (fun k => (eAct.symm k).1 ∈ seams) ↔ u ∈ seams := by simp [u]
        by_cases ho' : u = o_c
        · rw [if_pos (h1.mpr ho'), if_pos ho', hseams_card]
        · rw [if_neg (mt h1.mp ho'), if_neg ho']
          by_cases hs' : u ∈ seams
          · rw [if_pos (h2.mpr hs'), if_pos hs']
          · rw [if_neg (mt h2.mp hs'), if_neg hs']
      -- Match `signK` (mapping `symDiff` on `Fin active.card` to `Fin S` and replacing `y` parity by `w_A` parity!)
      have hsign_eq :
          (-1 : K) ^ (∑ sp : Fin R, ∑ k ∈ Finset.univ.filter (fun k : Fin active.card => (i < k ∧ k ≤ i_e) ∨ (i_e < k ∧ k ≤ i)),
            ((∑ x ∈ y.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_A (eAct.symm k).1).1 sp, (2 * x + 1)) % 2)) =
          (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)),
            ((∑ x ∈ w_A.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_A w).1 sp, (2 * x + 1)) % 2)) := by
        congr 1; refine Finset.sum_congr rfl fun sp _ => ?_
        rw [hy_par sp]
        have hsub : (Finset.univ.filter (fun k : Fin active.card => (i < k ∧ k ≤ i_e) ∨ (i_e < k ∧ k ≤ i))).image (fun k => (eAct.symm k).1) ⊆
            Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)) := by
          intro w hw; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
          have hcond := (Finset.mem_filter.mp hk).2
          have hord : ∀ a c : Fin active.card, a < c ↔ (eAct.symm a).1 < (eAct.symm c).1 := fun a c =>
            ⟨fun hac => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
                           · exact (ne_of_lt hac) (eAct.symm.injective (Subtype.ext heq)).symm
                           · have := hmon (eAct.symm c) (eAct.symm a) hlt; simp at this; exact not_lt_of_gt hac this,
             fun hac => by have := hmon (eAct.symm a) (eAct.symm c) hac; simpa using this⟩
          have hord_le : ∀ a c : Fin active.card, a ≤ c ↔ (eAct.symm a).1 ≤ (eAct.symm c).1 := fun a c => by
            rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hord a c]
            exact or_congr Iff.rfl ⟨fun h => by rw [h], fun h => eAct.symm.injective (Subtype.ext h)⟩
          have hie_val : (eAct.symm i_e).1 = e_arr := by simp [i_e]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hord i k).mp h1, hie_val ▸ (hord_le k i_e).mp h2⟩
          · exact Or.inr ⟨hie_val ▸ (hord i_e k).mp h1, (hord_le k i).mp h2⟩
        rw [← Finset.sum_image (f := fun w : Fin S =>
              ((∑ x ∈ w_A.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_A w).1 sp, (2 * x + 1)) % 2))
            (fun _ _ _ _ h => eAct.symm.injective (Subtype.ext h))]
        refine Finset.sum_subset hsub fun w hw hnot => ?_
        have hcond := (Finset.mem_filter.mp hw).2
        by_cases hact : w ∈ active
        · exfalso; apply hnot
          have hord : ∀ a c : ↥active, a.1 < c.1 ↔ eAct a < eAct c := fun a c =>
            ⟨hmon a c, fun h => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
                                   · exact (ne_of_lt h) (congrArg eAct (Subtype.ext heq.symm))
                                   · exact not_lt_of_gt h (hmon c a hlt)⟩
          have hord_le : ∀ a c : ↥active, a.1 ≤ c.1 ↔ eAct a ≤ eAct c := fun a c => by
            rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hord a c]
            exact or_congr Iff.rfl ⟨fun h => congrArg eAct (Subtype.ext h), fun h => congrArg Subtype.val (eAct.injective h)⟩
          refine Finset.mem_image.mpr ⟨eAct ⟨w, hact⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have hi_eq : eAct ⟨u, hu_mem⟩ = i := by simp [u]
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hi_eq ▸ (hord ⟨u, hu_mem⟩ ⟨w, hact⟩).mp h1, (hord_le ⟨w, hact⟩ ⟨e_arr, he⟩).mp h2⟩
          · exact Or.inr ⟨(hord ⟨e_arr, he⟩ ⟨w, hact⟩).mp h1, hi_eq ▸ (hord_le ⟨w, hact⟩ ⟨u, hu_mem⟩).mp h2⟩
        · have htot : ∑ sp' : Fin R, ∑ x ∈ (I_A w).1 sp', (2 * x + 1) = 0 := (I_A w).2.trans (hsupp w hact)
          have hle0 := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_A w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
          have h0 : ∑ x ∈ (I_A w).1 sp, (2 * x + 1) = 0 := by omega
          simp [h0]
      dsimp only
      rw [hsign_eq]
      have hinner : ∀ (J1 J2 : ℤ) (hJ : J1 = J2),
          (∑ E'_A : Fin (Int.toNat ((E_A u + j.1 : ℤ) + 2 * J1) + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J1 ∧ E'_A.1 % 2 = (E_A u + j.1) % 2 then
              w_arr' j i (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
              (∑ F_A : StrictPartPow R E'_A.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_A.1 sp, (2 * x + 1)) (∑ x ∈ y.1 sp, (2 * x + 1))
                  (∑ x ∈ (I_A u).1 sp, (2 * x + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t')
                  (cauchyVerts (m := fun k => if k = i then ∑ x ∈ F_A.1 sp, (2 * x + 1) else ∑ x ∈ (I_A (eAct.symm k).1).1 sp, (2 * x + 1))
                    (fun k => if hk : k = i then ⟨F_A.1 sp, by simp [hk]⟩ else ⟨(I_A (eAct.symm k).1).1 sp, by simp [hk]⟩))))
            else 0) =
          (∑ E'_A : Fin (Int.toNat ((E_A u + j.1 : ℤ) + 2 * J2) + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J2 ∧ E'_A.1 % 2 = (E_A u + j.1) % 2 then
              w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
              (∑ F_A : StrictPartPow R E'_A.1,
                (∏ sp : Fin R, (twoPt (∑ x ∈ F_A.1 sp, (2 * x + 1)) (∑ x ∈ y.1 sp, (2 * x + 1))
                  (∑ x ∈ (I_A u).1 sp, (2 * x + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                  (cauchyVerts (m := fun w => if w = u then ∑ x ∈ F_A.1 sp, (2 * x + 1) else ∑ x ∈ (I_A w).1 sp, (2 * x + 1))
                    (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
            else 0) := by
        intro J1 J2 hJ; subst hJ
        refine Finset.sum_congr rfl fun E'_A _ => ?_
        split_ifs; swap; rfl
        have hw_eq : w_arr j u = w_arr' j i := by
          funext J; dsimp only [w_arr]; rw [dif_pos hu_mem]; simp [u]
        rw [hw_eq]; congr 1
        refine Finset.sum_congr rfl fun F_A _ => congrArg _ (Finset.prod_congr rfl fun sp _ => ?_)
        symm
        refine (pfaff_restrict_active t active eAct _ _ (fun w hw => ?_) hmon).trans ?_
        · have hne_u : w ≠ u := fun h => hw (h ▸ hu_mem)
          rw [if_neg hne_u]
          have htot : ∑ sp' : Fin R, ∑ x ∈ (I_A w).1 sp', (2 * x + 1) = 0 := (I_A w).2.trans (hsupp w hw)
          have := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_A w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
        · congr 1; unfold cauchyVerts; congr 1; funext k; dsimp only
          have hiff : (eAct.symm k).1 = u ↔ k = i := ⟨fun h => eAct.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
          by_cases hk : k = i
          · subst hk; rw [dif_pos rfl, dif_pos rfl]
          · rw [dif_neg (mt hiff.mp hk), dif_neg hk]
      exact congrArg (_ * ·) (hinner _ _ hJ_eq)
    -- Swap `∑ y` inside `∑ u ∈ active` and `∑ E'_A`!
    have h1 : (∑ y : StrictPartPow R j.1,
        if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
          (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
          (∑ a : StrictPartPow R E_old,
            (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
              (cauchyVerts (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
        else 0) =
        ∑ y : StrictPartPow R j.1,
          ∑ u ∈ active,
            let symDiff : Finset (Fin S) :=
              Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
            let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
              ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
            let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
            signK *
            ∑ E'_A : Fin (B_cap + 1),
              if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + j.1) % 2 then
                w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                (if ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                  (∏ sp : Fin R, (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1)) ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                  (∑ F_A : StrictPartPow R E'_A.1,
                    (∏ sp : Fin R, (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_A u).1 sp, (2 * i + 1)) ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                      (cauchyVerts (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1) else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_A w).1 sp, by simp [hw]⟩))))
                else 0)
              else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ∀ sp : Fin R, (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2
      · simp only [if_pos hy, hy_step y hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun E'_A _ => ?_
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun F_A _ => by ring
        · simp
      · simp [hy]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E'_A _ => ?_
    by_cases hcond : (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧ E'_A.1 % 2 = (E_A u + j.1) % 2
    · simp only [if_pos hcond, ← Finset.mul_sum]
    · simp [hcond]
  · rw [if_neg hj, if_neg hj]

private lemma part11c_seam_elim_odd_pure (K : Type) [Field K] (S : ℕ)
    (t : Fin S → K) (ht : Function.Injective t)
    (activeO : Finset (Fin S)) (e_seam o_c : Fin S)
    (he : e_seam ∈ activeO) (ho : o_c ∈ activeO) (hne : e_seam ≠ o_c)
    (R m_O E'_O : ℕ) (E_O : Fin S → ℕ)
    (hEO_e : E_O e_seam = 0) (hsupp : ∀ u : Fin S, u ∉ activeO → E_O u = 0) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_tot := ∑ u ∈ activeO, E_O u
    ∃ (oValid : Fin S → Fin (E_tot + 3 * m_O + 1) → Bool)
      (oCoeff : Fin S → Fin (E_tot + 3 * m_O + 1) → K),
      (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_O + 1)), oValid u e' = true →
        let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_O w
        u ∈ activeO.erase e_seam ∧
        E''_O e_seam = 0 ∧
        (∀ w : Fin S, w ∉ activeO → E''_O w = 0) ∧
        e'.1 % 2 = (E_O u + m_O) % 2 ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E''_O w) ≤
            E_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E_O w) + c_w * m_O)) ∧
      ∀ (I_O : ∀ u : Fin S, StrictPartPow R (E_O u))
        (w_O : StrictPartPow R m_O),
        (∑ F_O : StrictPartPow R E'_O,
          (∏ sp : Fin R,
            (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_seam then ∑ i ∈ F_O.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_seam then ⟨F_O.1 sp, by simp [hw]⟩
                  else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
        ∑ u ∈ activeO.erase e_seam,
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u)
          let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
            ((∑ i ∈ w_O.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_O w).1 sp, (2 * i + 1)) % 2))
          signO *
          ∑ e' : Fin (E_tot + 3 * m_O + 1),
            if oValid u e' = true then
              oCoeff u e' *
              (∑ F_out : StrictPartPow R e'.1,
                (∏ sp : Fin R,
                  (twoPt (∑ i ∈ F_out.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1))
                    (∑ i ∈ (I_O u).1 sp, (2 * i + 1))
                    ⟨(I_O u).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_out.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry t)
                    (cauchyVerts
                      (m := fun w => if w = u then ∑ i ∈ F_out.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = u then ⟨F_out.1 sp, by simp [hw]⟩
                        else ⟨(I_O w).1 sp, by simp [hw]⟩))))
            else 0 := by
  intro twoPt E_tot
  by_cases hlt : E'_O < m_O
  · refine ⟨fun _ _ => false, fun _ _ => 0, fun _ _ h => by simp at h, ?_⟩
    intro I_O w_O
    simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, mul_zero]
    refine Finset.sum_eq_zero fun F_O _ => ?_
    have hex : ∃ sp : Fin R, (∑ i ∈ F_O.1 sp, (2 * i + 1)) < (∑ i ∈ w_O.1 sp, (2 * i + 1)) := by
      by_contra hall; push Not at hall
      have hle : m_O ≤ E'_O := by rw [← w_O.2, ← F_O.2]; exact Finset.sum_le_sum fun sp _ => hall sp
      omega
    obtain ⟨sp, hsp⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [twoPt]; rw [local_conc_step8.1.1 _ _ _ _ hsp]; simp), zero_mul]
  · by_cases hpar : (E'_O + m_O) % 2 = 1
    · refine ⟨fun _ _ => false, fun _ _ => 0, fun _ _ h => by simp at h, ?_⟩
      intro I_O w_O
      simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, mul_zero]
      refine Finset.sum_eq_zero fun F_O _ => ?_
      have hex : ∃ sp : Fin R, ((∑ i ∈ F_O.1 sp, (2 * i + 1)) + (∑ i ∈ w_O.1 sp, (2 * i + 1)) + 0) % 2 = 1 := by
        by_contra hall; push Not at hall
        have hsum := sum_mod2_eq Finset.univ
          (fun sp => (∑ i ∈ F_O.1 sp, (2 * i + 1)) + (∑ i ∈ w_O.1 sp, (2 * i + 1))) (fun _ => 0)
          (fun sp _ => by have := hall sp; omega)
        rw [Finset.sum_add_distrib, Finset.sum_const_zero, Nat.zero_mod, F_O.2, w_O.2] at hsum; omega
      obtain ⟨sp, hsp⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by dsimp only [twoPt]; rw [local_conc_step3.2.1 _ _ _ _ _ _ hsp]; simp), zero_mul]
    · have hle : m_O ≤ E'_O := by omega
      have hJ0_eq : E'_O = 0 + m_O + 2 * ((E'_O - m_O) / 2) := by omega
      let eAct : ↥activeO ≃ Fin activeO.card := (activeO.orderIsoOfFin rfl).toEquiv.symm
      have hmon : ∀ a c : ↥activeO, a.1 < c.1 → (eAct a).1 < (eAct c).1 :=
        fun a c hac => (activeO.orderIsoOfFin rfl).symm.strictMono hac
      let t_act : Fin activeO.card → K := fun i => t (eAct.symm i).1
      have ht_inj : Function.Injective t_act := fun a c h => eAct.symm.injective (Subtype.ext (ht h))
      let i_e : Fin activeO.card := eAct ⟨e_seam, he⟩
      let i_o : Fin activeO.card := eAct ⟨o_c, ho⟩
      have hio_ne : i_o ≠ i_e := fun h => hne (congrArg Subtype.val (eAct.injective h.symm))
      let seams_act : Finset (Fin activeO.card) := {i_e}
      let L_A : ℕ := m_O + 1
      let J_0 : ℕ := (E'_O - m_O) / 2
      obtain ⟨w_arr, hw_arr⟩ := single_species_K_arrival_m K activeO.card t_act ht_inj i_e i_o hio_ne
        seams_act (Finset.mem_singleton_self _) (by simp [seams_act, hio_ne]) L_A (by omega) J_0
      let J_max_arr : Fin activeO.card → ℤ := fun u =>
        if u = i_o then (seams_act.card * (L_A - 1) : ℤ)
        else if u ∈ seams_act then -(L_A : ℤ) else -1
      let oValid : Fin S → Fin (E_tot + 3 * m_O + 1) → Bool := fun u e' =>
        if hu : u ∈ activeO then
          decide (u ≠ e_seam ∧ (e'.1 : ℤ) ≤ (E_O u + m_O : ℤ) + 2 * J_max_arr (eAct ⟨u, hu⟩) ∧
            e'.1 % 2 = (E_O u + m_O) % 2)
        else false
      let oCoeff : Fin S → Fin (E_tot + 3 * m_O + 1) → K := fun u e' =>
        if hu : u ∈ activeO then w_arr (eAct ⟨u, hu⟩) (((e'.1 : ℤ) - (E_O u + m_O : ℤ)) / 2) else 0
      refine ⟨oValid, oCoeff, ?_, ?_⟩
      · intro u e' hvld E''_O
        by_cases hu : u ∈ activeO
        · dsimp only [oValid] at hvld; rw [dif_pos hu, decide_eq_true_eq] at hvld
          obtain ⟨hue, hle_J, hpar_e⟩ := hvld
          refine ⟨Finset.mem_erase.mpr ⟨hue, hu⟩, by dsimp [E''_O]; rw [if_neg hue.symm, hEO_e],
            fun w hw => by dsimp [E''_O]; rw [if_neg (fun h : w = u => hw (h.symm ▸ hu)), hsupp w hw], hpar_e, ?_⟩
          intro c_w hcw
          by_cases huo : u = o_c
          · subst huo
            have hJ : J_max_arr (eAct ⟨u, hu⟩) = (m_O : ℤ) := by
              dsimp only [J_max_arr]; rw [if_pos rfl]; simp [seams_act, L_A]
            have hE_o : e'.1 ≤ E_O u + 3 * m_O := by omega
            have hsum_eq : (∑ w ∈ activeO.erase u, E''_O w) = ∑ w ∈ activeO.erase u, E_O w :=
              Finset.sum_congr rfl fun w hw => by dsimp [E''_O]; rw [if_neg (Finset.ne_of_mem_erase hw)]
            have h1 : E''_O u = e'.1 := if_pos rfl
            rw [h1, hsum_eq]
            have h3m : 3 * m_O ≤ c_w * m_O := Nat.mul_le_mul_right m_O hcw; omega
          · have hiu_o : eAct ⟨u, hu⟩ ≠ i_o := fun h => huo (congrArg Subtype.val (eAct.injective h))
            have hiu_e : eAct ⟨u, hu⟩ ∉ seams_act := by
              simp [seams_act]; exact fun h => hue (congrArg Subtype.val (eAct.injective h))
            have hJ : J_max_arr (eAct ⟨u, hu⟩) = -1 := by dsimp [J_max_arr]; rw [if_neg hiu_o, if_neg hiu_e]
            have hE_u : e'.1 ≤ E_O u + m_O := by omega
            have hu_mem : u ∈ activeO.erase o_c := Finset.mem_erase.mpr ⟨huo, hu⟩
            have hEo_eq : E''_O o_c = E_O o_c := if_neg (Ne.symm huo)
            have hsum_er : (∑ w ∈ activeO.erase o_c, E''_O w) + E_O u = (∑ w ∈ activeO.erase o_c, E_O w) + e'.1 := by
              rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ E_O hu_mem]
              have hrest : (∑ w ∈ (activeO.erase o_c).erase u, E''_O w) = ∑ w ∈ (activeO.erase o_c).erase u, E_O w :=
                Finset.sum_congr rfl fun w hw => by dsimp [E''_O]; rw [if_neg (Finset.ne_of_mem_erase hw)]
              have h1 : E''_O u = e'.1 := if_pos rfl
              rw [h1, hrest]; omega
            have hmul := Nat.mul_le_mul_left c_w (show (∑ w ∈ activeO.erase o_c, E''_O w) ≤ (∑ w ∈ activeO.erase o_c, E_O w) + m_O by omega)
            rw [Nat.mul_add] at hmul; rw [hEo_eq]; omega
        · dsimp only [oValid] at hvld; rw [dif_neg hu] at hvld; cases hvld
      · intro I_O w_O
        let E_act : Fin activeO.card → ℕ := fun i => E_O (eAct.symm i).1
        let I_act : ∀ i : Fin activeO.card, StrictPartPow R (E_act i) := fun i => I_O (eAct.symm i).1
        have hE_old_eq : E_act i_e + m_O + 2 * J_0 = E'_O := by
          dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hEO_e]; exact hJ0_eq.symm
        have hIe0 : ∀ sp : Fin R, (I_act i_e).1 sp = ∅ := by
          intro sp
          have htot : ∑ s : Fin R, ∑ i ∈ (I_act i_e).1 s, (2 * i + 1) = 0 := by
            rw [(I_act i_e).2]; dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; exact hEO_e
          have h0 : ∑ i ∈ (I_act i_e).1 sp, (2 * i + 1) = 0 := by
            have := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_act i_e).1 s, (2 * i + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
          by_contra hne'; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have := Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hx; omega
        have hK := hw_arr R E_act m_O I_act w_O
        have hLHS_eq :
            (∑ F_O : StrictPartPow R E'_O,
              (∏ sp : Fin R, (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                (cauchyVerts (m := fun w => if w = e_seam then ∑ i ∈ F_O.1 sp, (2 * i + 1) else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_O.1 sp, by simp [hw]⟩ else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
            ∑ a : StrictPartPow R (E_act i_e + m_O + 2 * J_0),
              (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1))
                (∑ i ∈ (I_act i_e).1 sp, (2 * i + 1)) ⟨(I_act i_e).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R, pfaffianList (cauchyPairEntry t_act)
                (cauchyVerts (m := fun w => if w = i_e then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_act w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = i_e then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_act w).1 sp, by simp [hw]⟩))) := by
          have hcast : ∀ (d : ℕ) (hd : d = E'_O),
              (∑ F_O : StrictPartPow R E'_O,
                (∏ sp : Fin R, (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t)
                  (cauchyVerts (m := fun w => if w = e_seam then ∑ i ∈ F_O.1 sp, (2 * i + 1) else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_O.1 sp, by simp [hw]⟩ else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
              ∑ a : StrictPartPow R d,
                (∏ sp : Fin R, (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1))
                  (∑ i ∈ (I_act i_e).1 sp, (2 * i + 1)) ⟨(I_act i_e).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
                (∏ sp : Fin R, pfaffianList (cauchyPairEntry t_act)
                  (cauchyVerts (m := fun w => if w = i_e then ∑ i ∈ a.1 sp, (2 * i + 1) else ∑ i ∈ (I_act w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = i_e then ⟨a.1 sp, by simp [hw]⟩ else ⟨(I_act w).1 sp, by simp [hw]⟩))) := by
            intro d hd; subst hd
            refine Finset.sum_congr rfl fun F_O _ => ?_
            congr 1
            · refine Finset.prod_congr rfl fun sp _ => ?_
              have hsp0 := hIe0 sp
              have hcast_sp : ∀ (S0 : Finset ℕ) (h0 : S0 = ∅),
                  (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K) =
                  (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1)) (∑ i ∈ S0, (2 * i + 1))
                    ⟨S0, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K) := by rintro _ rfl; simp
              exact hcast_sp _ hsp0
            · refine Finset.prod_congr rfl fun sp _ => ?_
              refine (pfaff_restrict_active t activeO eAct _ _ (fun w hw => ?_) hmon).trans ?_
              · have hne_e : w ≠ e_seam := fun h => hw (h ▸ he)
                rw [if_neg hne_e]
                have htot : ∑ sp' : Fin R, ∑ i ∈ (I_O w).1 sp', (2 * i + 1) = 0 := (I_O w).2.trans (hsupp w hw)
                have := Finset.single_le_sum (f := fun sp' => ∑ i ∈ (I_O w).1 sp', (2 * i + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
              · congr 1; unfold cauchyVerts; congr 1; funext i; dsimp only
                have hiff : (eAct.symm i).1 = e_seam ↔ i = i_e := ⟨fun h => eAct.symm.injective (Subtype.ext (by simpa [i_e] using h)), fun h => by rw [h]; simp [i_e]⟩
                by_cases hi : i = i_e
                · subst hi; rw [dif_pos (by simp [i_e]), dif_pos rfl]
                · rw [dif_neg (mt hiff.mp hi), dif_neg hi]
          exact hcast _ hE_old_eq
        rw [hLHS_eq, hK]
        -- Drop `i = i_e` (since `J_max_arr i_e = -(m_O + 1)` gives `(0 + m_O) + 2 * (-(m_O + 1)) < 0`)!
        have hie_zero : ∀ (c : K) (g : Fin (Int.toNat ((E_act i_e + m_O : ℤ) + 2 * J_max_arr i_e) + 1) → K),
            c * (∑ E'_A : Fin (Int.toNat ((E_act i_e + m_O : ℤ) + 2 * J_max_arr i_e) + 1),
              if (E'_A.1 : ℤ) ≤ (E_act i_e + m_O : ℤ) + 2 * J_max_arr i_e ∧ E'_A.1 % 2 = (E_act i_e + m_O) % 2 then
                g E'_A
              else 0) = 0 := by
          intro c g; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun E'_A _ => ?_
          have hEe_act : E_act i_e = 0 := by simp [E_act, i_e, hEO_e]
          have hJ_e : J_max_arr i_e = -(m_O + 1 : ℤ) := by
            dsimp only [J_max_arr]; rw [if_neg hio_ne.symm, if_pos (Finset.mem_singleton_self _)]; simp [L_A]
          rw [if_neg (by omega)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i_e)]
        have hie_term :
            (let symDiff := Finset.univ.filter fun w : Fin activeO.card => (i_e < w ∧ w ≤ i_e) ∨ (i_e < w ∧ w ≤ i_e)
             let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
               ((∑ i ∈ w_O.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_act w).1 sp, (2 * i + 1)) % 2))
             let B_cap := Int.toNat ((E_act i_e + m_O : ℤ) + 2 * J_max_arr i_e)
             signK * ∑ E'_A : Fin (B_cap + 1),
               if (E'_A.1 : ℤ) ≤ (E_act i_e + m_O : ℤ) + 2 * J_max_arr i_e ∧ E'_A.1 % 2 = (E_act i_e + m_O) % 2 then
                 w_arr i_e (((E'_A.1 : ℤ) - (E_act i_e + m_O : ℤ)) / 2) *
                 ∑ F_A : StrictPartPow R E'_A.1,
                   (∏ sp : Fin R, (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1)) (∑ i ∈ w_O.1 sp, (2 * i + 1))
                     (∑ i ∈ (I_act i_e).1 sp, (2 * i + 1)) ⟨(I_act i_e).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                   (∏ sp : Fin R, pfaffianList (cauchyPairEntry t_act)
                     (cauchyVerts (m := fun w => if w = i_e then ∑ i ∈ F_A.1 sp, (2 * i + 1) else ∑ i ∈ (I_act w).1 sp, (2 * i + 1))
                       (fun w => if hw : w = i_e then ⟨F_A.1 sp, by simp [hw]⟩ else ⟨(I_act w).1 sp, by simp [hw]⟩)))
               else 0) = 0 := hie_zero _ _
        rw [hie_term, add_zero]
        refine Finset.sum_bij (fun i _ => (eAct.symm i).1)
          (fun i hi => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hi) (eAct.symm.injective (Subtype.ext (by simpa [i_e] using h))), (eAct.symm i).2⟩)
          (fun _ _ _ _ h => eAct.symm.injective (Subtype.ext h))
          (fun u hu => ⟨eAct ⟨u, (Finset.mem_erase.mp hu).2⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hu).1 (congrArg Subtype.val (eAct.injective h)), Finset.mem_univ _⟩, by simp⟩)
          (fun i hi => ?_)
        let u := (eAct.symm i).1
        have hu_mem : u ∈ activeO := (eAct.symm i).2
        have hu_ne : u ≠ e_seam := fun h => (Finset.ne_of_mem_erase hi) (eAct.symm.injective (Subtype.ext (by simpa [i_e] using h)))
        -- Match `signO`!
        have hsign_eq :
            (-1 : K) ^ (∑ sp : Fin R, ∑ k ∈ Finset.univ.filter (fun k : Fin activeO.card => (i < k ∧ k ≤ i_e) ∨ (i_e < k ∧ k ≤ i)),
              ((∑ x ∈ w_O.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_act k).1 sp, (2 * x + 1)) % 2)) =
            (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u)),
              ((∑ x ∈ w_O.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_O w).1 sp, (2 * x + 1)) % 2)) := by
          congr 1; refine Finset.sum_congr rfl fun sp _ => ?_
          have hord : ∀ a c : Fin activeO.card, a < c ↔ (eAct.symm a).1 < (eAct.symm c).1 := fun a c =>
            ⟨fun hac => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
                           · exact (ne_of_lt hac) (eAct.symm.injective (Subtype.ext heq)).symm
                           · have := hmon (eAct.symm c) (eAct.symm a) hlt; simp at this; exact not_lt_of_gt hac this,
             fun hac => by have := hmon (eAct.symm a) (eAct.symm c) hac; simpa using this⟩
          have hord_le : ∀ a c : Fin activeO.card, a ≤ c ↔ (eAct.symm a).1 ≤ (eAct.symm c).1 := fun a c => by
            rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hord a c]
            exact or_congr Iff.rfl ⟨fun h => by rw [h], fun h => eAct.symm.injective (Subtype.ext h)⟩
          have hie_val : (eAct.symm i_e).1 = e_seam := by simp [i_e]
          have hsub : (Finset.univ.filter (fun k : Fin activeO.card => (i < k ∧ k ≤ i_e) ∨ (i_e < k ∧ k ≤ i))).image (fun k => (eAct.symm k).1) ⊆
              Finset.univ.filter (fun w : Fin S => (u < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u)) := by
            intro w hw; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(hord i k).mp h1, hie_val ▸ (hord_le k i_e).mp h2⟩
            · exact Or.inr ⟨hie_val ▸ (hord i_e k).mp h1, (hord_le k i).mp h2⟩
          rw [← Finset.sum_image (f := fun w : Fin S =>
                ((∑ x ∈ w_O.1 sp, (2 * x + 1)) % 2) * ((∑ x ∈ (I_O w).1 sp, (2 * x + 1)) % 2))
              (fun _ _ _ _ h => eAct.symm.injective (Subtype.ext h))]
          refine Finset.sum_subset hsub fun w hw hnot => ?_
          by_cases hact : w ∈ activeO
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨eAct ⟨w, hact⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            have hi_eq : eAct ⟨u, hu_mem⟩ = i := by simp [u]
            rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(hord i (eAct ⟨w, hact⟩)).mpr (by simpa [u] using h1), (hord_le (eAct ⟨w, hact⟩) i_e).mpr (by simpa [hie_val] using h2)⟩
            · exact Or.inr ⟨(hord i_e (eAct ⟨w, hact⟩)).mpr (by simpa [hie_val] using h1), (hord_le (eAct ⟨w, hact⟩) i).mpr (by simpa [u] using h2)⟩
          · have htot : ∑ sp' : Fin R, ∑ x ∈ (I_O w).1 sp', (2 * x + 1) = 0 := (I_O w).2.trans (hsupp w hact)
            have := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_O w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
            have h0 : ∑ x ∈ (I_O w).1 sp, (2 * x + 1) = 0 := by omega
            simp [h0]
        dsimp only
        rw [hsign_eq]; congr 1
        -- Reindex `Fin (B_cap + 1)` into `Fin (E_tot + 3 * m_O + 1)`
        have hB_le : Int.toNat ((E_act i + m_O : ℤ) + 2 * J_max_arr i) ≤ E_tot + 3 * m_O := by
          have hEu_le : E_O u ≤ E_tot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
          have hJ_le : J_max_arr i ≤ (m_O : ℤ) := by
            dsimp only [J_max_arr]; split_ifs
            · simp [seams_act, L_A]
            · simp [L_A]; omega
            · omega
          change Int.toNat ((E_O u + m_O : ℤ) + 2 * J_max_arr i) ≤ _; omega
        let emb : Fin (Int.toNat ((E_act i + m_O : ℤ) + 2 * J_max_arr i) + 1) ↪ Fin (E_tot + 3 * m_O + 1) :=
          ⟨fun e' => ⟨e'.1, by have := e'.2; omega⟩, fun a c h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun e' _ => ?_
          have hvld_iff : oValid (eAct.symm i).1 (emb e') = true ↔
              (e'.1 : ℤ) ≤ (E_act i + m_O : ℤ) + 2 * J_max_arr i ∧ e'.1 % 2 = (E_act i + m_O) % 2 := by
            have hemb_val : (emb e').1 = e'.1 := rfl
            change oValid u (emb e') = true ↔ _
            dsimp only [oValid, E_act]; rw [dif_pos hu_mem, decide_eq_true_eq, hemb_val]
            have hi_eq : eAct ⟨u, hu_mem⟩ = i := by simp [u]
            rw [hi_eq]; exact ⟨fun h => h.2, fun h => ⟨hu_ne, h⟩⟩
          by_cases hcond : (e'.1 : ℤ) ≤ (E_act i + m_O : ℤ) + 2 * J_max_arr i ∧ e'.1 % 2 = (E_act i + m_O) % 2
          · rw [if_pos (hvld_iff.mpr hcond), if_pos hcond]
            have hc_eq : oCoeff (eAct.symm i).1 (emb e') = w_arr i (((e'.1 : ℤ) - (E_act i + m_O : ℤ)) / 2) := by
              have hemb_val : (emb e').1 = e'.1 := rfl
              change oCoeff u (emb e') = _
              dsimp only [oCoeff, E_act]; rw [dif_pos hu_mem, hemb_val]
              have hi_eq : eAct ⟨u, hu_mem⟩ = i := by simp [u]
              rw [hi_eq]
            rw [hc_eq]; congr 1
            refine Finset.sum_congr rfl fun F_out _ => congrArg _ (Finset.prod_congr rfl fun sp _ => ?_)
            refine (pfaff_restrict_active t activeO eAct _ _ (fun w hw => ?_) hmon).trans ?_
            · have hne_u : w ≠ u := fun h => hw (h ▸ hu_mem)
              rw [if_neg hne_u]
              have htot : ∑ sp' : Fin R, ∑ x ∈ (I_O w).1 sp', (2 * x + 1) = 0 := (I_O w).2.trans (hsupp w hw)
              have := Finset.single_le_sum (f := fun sp' => ∑ x ∈ (I_O w).1 sp', (2 * x + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp); omega
            · congr 1; unfold cauchyVerts; congr 1; funext k; dsimp only
              have hiff : (eAct.symm k).1 = u ↔ k = i := ⟨fun h => eAct.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
              by_cases hk : k = i
              · subst hk; rw [dif_pos rfl, dif_pos rfl]
              · rw [dif_neg (mt hiff.mp hk), dif_neg hk]
          · rw [if_neg (mt hvld_iff.mp hcond), if_neg hcond]
        · intro e' _ hnot
          have hfalse : oValid (eAct.symm i).1 e' = false := by
            change oValid u e' = false
            by_contra htrue; simp only [Bool.not_eq_false] at htrue
            dsimp only [oValid] at htrue; rw [dif_pos hu_mem, decide_eq_true_eq] at htrue
            have hi_eq : eAct ⟨u, hu_mem⟩ = i := by simp [u]
            rw [hi_eq] at htrue
            apply hnot
            exact Finset.mem_map.mpr ⟨⟨e'.1, by change e'.1 < Int.toNat ((E_O u + m_O : ℤ) + 2 * J_max_arr i) + 1; omega⟩,
              Finset.mem_univ _, Fin.ext rfl⟩
          rw [hfalse]; simp

/-! ## Section 5: Part (11d) — Chunk splitting, parity-defect sign identity, & 3-layer bounds -/

private lemma part11d_chunk_split (M_ch r₀ E : ℕ) (_hM : 1 ≤ M_ch) (hr : 1 ≤ r₀) :
    ∃ eChunk :
      StrictPartPow (M_ch * r₀) E ≃
      Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1,
      ∀ (F : StrictPartPow (M_ch * r₀) E) (j : Fin M_ch) (sp : Fin r₀),
        ((eChunk F).2 j).1 sp =
          F.1 ⟨j.1 * r₀ + sp.1, by
            have hj := j.2; have hsp := sp.2
            calc j.1 * r₀ + sp.1 < j.1 * r₀ + r₀ := Nat.add_lt_add_left hsp _
              _ = (j.1 + 1) * r₀ := by ring
              _ ≤ M_ch * r₀ := Nat.mul_le_mul_right _ hj⟩ := by
  have hr_pos : 0 < r₀ := by omega
  let eProd : Fin M_ch × Fin r₀ ≃ Fin (M_ch * r₀) :=
    { toFun := fun p => ⟨p.1.1 * r₀ + p.2.1, by
        have hj := p.1.2; have hsp := p.2.2
        calc p.1.1 * r₀ + p.2.1 < p.1.1 * r₀ + r₀ := Nat.add_lt_add_left hsp _
          _ = (p.1.1 + 1) * r₀ := by ring
          _ ≤ M_ch * r₀ := Nat.mul_le_mul_right _ hj⟩
      invFun := fun k => (⟨k.1 / r₀, Nat.div_lt_of_lt_mul (mul_comm M_ch r₀ ▸ k.2)⟩, ⟨k.1 % r₀, Nat.mod_lt _ hr_pos⟩)
      left_inv := fun ⟨j, sp⟩ => Prod.ext
        (Fin.ext (by dsimp; rw [mul_comm j.1 r₀, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt sp.2, add_zero]))
        (Fin.ext (by dsimp; rw [mul_comm j.1 r₀, Nat.mul_add_mod, Nat.mod_eq_of_lt sp.2]))
      right_inv := fun k => Fin.ext (by dsimp; rw [mul_comm (k.1 / r₀) r₀, Nat.div_add_mod]) }
  let toF : StrictPartPow (M_ch * r₀) E →
      Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1 := fun F =>
    let eFun : Fin M_ch → Fin (E + 1) := fun j =>
      ⟨∑ sp : Fin r₀, ∑ i ∈ F.1 (eProd (j, sp)), (2 * i + 1), by
        have hsum : ∑ j' : Fin M_ch, ∑ sp : Fin r₀, ∑ i ∈ F.1 (eProd (j', sp)), (2 * i + 1) = E := by
          rw [← Fintype.sum_prod_type', Fintype.sum_equiv eProd _ (fun k => ∑ i ∈ F.1 k, (2 * i + 1)) (fun _ => rfl)]
          exact F.2
        have hle := Finset.single_le_sum (f := fun j' : Fin M_ch => ∑ sp : Fin r₀, ∑ i ∈ F.1 (eProd (j', sp)), (2 * i + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega⟩
    ⟨⟨eFun, by
      dsimp only [eFun]
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv eProd _ (fun k => ∑ i ∈ F.1 k, (2 * i + 1)) (fun _ => rfl)]
      exact F.2⟩,
     fun j => ⟨fun sp => F.1 (eProd (j, sp)), rfl⟩⟩
  let invF : (Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
      ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1) → StrictPartPow (M_ch * r₀) E := fun ⟨e, F_ch⟩ =>
    ⟨fun k => (F_ch (eProd.symm k).1).1 (eProd.symm k).2, by
      have hsymm : ∀ p : Fin M_ch × Fin r₀,
          ∑ i ∈ (F_ch (eProd.symm (eProd p)).1).1 (eProd.symm (eProd p)).2, (2 * i + 1) =
          ∑ i ∈ (F_ch p.1).1 p.2, (2 * i + 1) := fun p => by rw [Equiv.symm_apply_apply]
      rw [← Fintype.sum_equiv eProd (fun p => ∑ i ∈ (F_ch p.1).1 p.2, (2 * i + 1)) _ (fun p => (hsymm p).symm),
          Fintype.sum_prod_type]
      calc ∑ j : Fin M_ch, ∑ sp : Fin r₀, ∑ i ∈ (F_ch j).1 sp, (2 * i + 1)
          = ∑ j : Fin M_ch, (e.1 j).1 := Finset.sum_congr rfl fun j _ => (F_ch j).2
        _ = E := e.2⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, fun F j sp => rfl⟩
  · intro F; apply Subtype.ext; funext k; dsimp only [invF, toF]; rw [Equiv.apply_symm_apply]
  · intro x
    have hsigma_eq : ∀ (a c : Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
        ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1),
        a.1 = c.1 → (∀ j sp, (a.2 j).1 sp = (c.2 j).1 sp) → a = c := by
      rintro ⟨e1, f1⟩ ⟨e2, f2⟩ h1 h2
      dsimp only at h1 h2; subst h1
      congr 1; funext j; apply Subtype.ext; funext sp; exact h2 j sp
    apply hsigma_eq
    · apply Subtype.ext; funext j; apply Fin.ext
      dsimp only [toF, invF]
      have hEq : ∀ sp : Fin r₀,
          ∑ i ∈ (x.2 (eProd.symm (eProd (j, sp))).1).1 (eProd.symm (eProd (j, sp))).2, (2 * i + 1) =
          ∑ i ∈ (x.2 j).1 sp, (2 * i + 1) := fun sp => by rw [Equiv.symm_apply_apply]
      rw [Finset.sum_congr rfl fun sp _ => hEq sp]; exact (x.2 j).2
    · intro j sp; dsimp only [toF, invF]; rw [Equiv.symm_apply_apply]

private lemma part11d_parity_defect (a_ev a_od b_ev b_od : ℕ) :
    (a_ev * b_ev + a_od * b_od) % 2 =
      (((a_ev + a_od) % 2) * b_od + a_od * ((b_ev + b_od) % 2) +
       ((a_ev + a_od) % 2) * ((b_ev + b_od) % 2)) % 2 := by
  have h1 : a_ev % 2 = 0 ∨ a_ev % 2 = 1 := by omega
  have h2 : a_od % 2 = 0 ∨ a_od % 2 = 1 := by omega
  have h3 : b_ev % 2 = 0 ∨ b_ev % 2 = 1 := by omega
  have h4 : b_od % 2 = 0 ∨ b_od % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    simp [Nat.add_mod, Nat.mul_mod, h1, h2, h3, h4]

private lemma part11d_potential_bounds :
    (∀ (P b H_en g s_cnt m_A m_O m_B E_ev_u E_od_u E_B_u E'_ev E'_od E'_B : ℕ),
      1 ≤ P → 1 ≤ b → 1 ≤ g → s_cnt ≤ g →
      let L_cut : ℕ := P * (m_A + H_en) + b * m_O + m_B + 1
      ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-1) →
        P * E'_ev + b * E'_od + E'_B ≤ P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B) ∧
      ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) +
            2 * (s_cnt * (L_cut - 1) : ℤ) →
        P * E'_ev + b * E'_od + E'_B ≤
          P * E_ev_u + b * E_od_u + E_B_u +
            (1 + 5 * g) * (P * (m_A + H_en) + b * m_O + m_B)) ∧
      (E_od_u = 0 → E_B_u = 0 →
        (P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-(L_cut : ℤ)) →
        E'_ev + m_A + 2 * H_en ≤ E_ev_u ∧
        P * E'_ev + b * E'_od + E'_B + P * (m_A + 2 * H_en) + b * m_O + m_B ≤ P * E_ev_u)) ∧
    (∀ (P b g s_cnt E_max m_A m_O m_B E_ev_e E'_ev E'_od E'_B : ℕ),
      1 ≤ P → 1 ≤ b → s_cnt ≤ g → E_ev_e ≤ E_max →
      let L_exp_3 : ℕ := P * (E_max + m_A + 1) + b * m_O + m_B + 1
      (¬ ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_e + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (-(L_exp_3 : ℤ)))) ∧
      ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          (P * (0 + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (s_cnt * (L_exp_3 - 1) : ℤ) →
        P * E'_ev + b * E'_od + E'_B ≤ (2 * g + 1) * (P * (E_max + m_A + 1) + b * m_O + m_B))) ∧
    (∀ (D g W T H_en N_cross N_exp : ℕ),
      1 ≤ g → 1 ≤ T → 4 * 10 ^ 10 ≤ D →
      T * N_cross ≤ 17688 * D * W →
      D ^ 4 * N_exp ≤ N_cross →
      N_exp ≤ W / (D * T) ∧
      T * (N_exp * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
      (2 * g + 1) * 1650000 * D ^ 2 * H_en ≤ (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en ∧
      (1 + 5 * g) * (330000 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤
        (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P b H_en g s_cnt m_A m_O m_B E_ev_u E_od_u E_B_u E'_ev E'_od E'_B hP _hb _hg hs L_cut
    refine ⟨fun h => by exact_mod_cast (by push_cast at h ⊢; linarith :
      (P * E'_ev + b * E'_od + E'_B : ℤ) ≤ (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ)),
      fun h => ?_, fun hO0 hB0 h => ?_⟩
    · have h1 : s_cnt * (L_cut - 1) ≤ g * (P * (m_A + H_en) + b * m_O + m_B) := by
        have hL : L_cut - 1 = P * (m_A + H_en) + b * m_O + m_B := by dsimp [L_cut]
        rw [hL]; exact Nat.mul_le_mul_right _ hs
      have hZ : (P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          (P * E_ev_u + b * E_od_u + E_B_u + (1 + 5 * g) * (P * (m_A + H_en) + b * m_O + m_B) : ℤ) := by
        have hP0 : (0 : ℤ) ≤ (P : ℤ) := by positivity
        have hH0 : (0 : ℤ) ≤ (H_en : ℤ) := by positivity
        have hg0 : (0 : ℤ) ≤ (g : ℤ) := by positivity
        have h1Z : (s_cnt : ℤ) * ((L_cut : ℤ) - 1) ≤ (g : ℤ) * ((P : ℤ) * ((m_A : ℤ) + (H_en : ℤ)) + (b : ℤ) * (m_O : ℤ) + (m_B : ℤ)) := by
          have : (L_cut : ℤ) - 1 = ((L_cut - 1 : ℕ) : ℤ) := by dsimp [L_cut]; omega
          rw [this]; exact_mod_cast h1
        have hPH : (0 : ℤ) ≤ (P : ℤ) * (H_en : ℤ) := mul_nonneg hP0 hH0
        have hS0 : (0 : ℤ) ≤ (P : ℤ) * ((m_A : ℤ) + (H_en : ℤ)) + (b : ℤ) * (m_O : ℤ) + (m_B : ℤ) := by positivity
        nlinarith
      exact_mod_cast hZ
    · subst hO0; subst hB0
      have h2 : P * E'_ev + b * E'_od + E'_B + P * (m_A + 2 * H_en) + b * m_O + m_B ≤ P * E_ev_u := by
        have hZ : (P * E'_ev + b * E'_od + E'_B + P * (m_A + 2 * H_en) + b * m_O + m_B : ℤ) ≤ (P * E_ev_u : ℤ) := by
          dsimp only [L_cut] at h; push_cast at h ⊢; linarith
        exact_mod_cast hZ
      refine ⟨?_, h2⟩
      have hPmul : P * (E'_ev + m_A + 2 * H_en) ≤ P * E_ev_u := by nlinarith
      exact Nat.le_of_mul_le_mul_left hPmul (by omega)
  · intro P b g s_cnt E_max m_A m_O m_B E_ev_e E'_ev E'_od E'_B hP _hb hs hEle L_exp_3
    constructor
    · intro h
      have hPmul : (P : ℤ) * (E_ev_e : ℤ) ≤ (P : ℤ) * (E_max : ℤ) := by exact_mod_cast Nat.mul_le_mul_left P hEle
      have hP1 : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
      dsimp only [L_exp_3] at h; push_cast at h
      have : (0 : ℤ) ≤ (P : ℤ) * (E'_ev : ℤ) + (b : ℤ) * (E'_od : ℤ) + (E'_B : ℤ) := by positivity
      have : (0 : ℤ) ≤ (P : ℤ) * (m_A : ℤ) + (b : ℤ) * (m_O : ℤ) + (m_B : ℤ) := by positivity
      nlinarith
    · intro h
      have hL : L_exp_3 - 1 = P * (E_max + m_A + 1) + b * m_O + m_B := by dsimp [L_exp_3]
      have h1 : s_cnt * (L_exp_3 - 1) ≤ g * (P * (E_max + m_A + 1) + b * m_O + m_B) := by
        rw [hL]; exact Nat.mul_le_mul_right _ hs
      have hZ : (P * E'_ev + b * E'_od + E'_B : ℤ) ≤
          ((2 * g + 1) * (P * (E_max + m_A + 1) + b * m_O + m_B) : ℤ) := by
        have h1Z : (s_cnt : ℤ) * ((L_exp_3 : ℤ) - 1) ≤ (g : ℤ) * ((P : ℤ) * ((E_max : ℤ) + (m_A : ℤ) + 1) + (b : ℤ) * (m_O : ℤ) + (m_B : ℤ)) := by
          have : (L_exp_3 : ℤ) - 1 = ((L_exp_3 - 1 : ℕ) : ℤ) := by dsimp [L_exp_3]; omega
          rw [this]; exact_mod_cast h1
        have : (0 : ℤ) ≤ (P : ℤ) * ((E_max : ℤ) + 1) := by positivity
        linarith
      exact_mod_cast hZ
  · intro D g W T H_en N_cross N_exp hg hT hD hNcross hNexp
    have hDT_pos : 0 < D * T := Nat.mul_pos (by omega) (by omega)
    have hTD4 : T * (D ^ 4 * N_exp) ≤ 17688 * D * W :=
      (Nat.mul_le_mul_left T hNexp).trans hNcross
    have hTD3 : D * (T * D ^ 3 * N_exp) ≤ D * (17688 * W) := by
      calc D * (T * D ^ 3 * N_exp) = T * (D ^ 4 * N_exp) := by ring
        _ ≤ 17688 * D * W := hTD4
        _ = D * (17688 * W) := by ring
    have hTD3' : T * D ^ 3 * N_exp ≤ 17688 * W := Nat.le_of_mul_le_mul_left hTD3 (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (Nat.le_div_iff_mul_le hDT_pos).mpr ?_
      have hD2 : 17688 ≤ D ^ 2 := by nlinarith
      refine Nat.le_of_mul_le_mul_right (c := 17688) ?_ (by omega)
      calc N_exp * (D * T) * 17688
          ≤ N_exp * (D * T) * D ^ 2 := Nat.mul_le_mul_left _ hD2
        _ = T * D ^ 3 * N_exp := by ring
        _ ≤ 17688 * W := hTD3'
        _ = W * 17688 := mul_comm _ _
    · have hcoeff : 17688 * 1650000 ≤ D := by omega
      have h1 : T * N_exp * (1650000 * D ^ 2) ≤ W := by
        have hstep : 17688 * (T * N_exp * (1650000 * D ^ 2)) ≤ 17688 * W := by
          calc 17688 * (T * N_exp * (1650000 * D ^ 2))
              = (17688 * 1650000) * (T * D ^ 2 * N_exp) := by ring
            _ ≤ D * (T * D ^ 2 * N_exp) := Nat.mul_le_mul_right _ hcoeff
            _ = T * D ^ 3 * N_exp := by ring
            _ ≤ 17688 * W := hTD3'
        exact Nat.le_of_mul_le_mul_left hstep (by omega)
      have h2g : 2 * g + 1 ≤ 1 + 5 * g := by omega
      calc T * (N_exp * ((2 * g + 1) * 1650000 * D ^ 2 * H_en))
          = (2 * g + 1) * (T * N_exp * (1650000 * D ^ 2)) * H_en := by ring
        _ ≤ (1 + 5 * g) * W * H_en := by
            have := Nat.mul_le_mul h2g h1
            exact Nat.mul_le_mul_right H_en this
    · have hpoly : (2 * g + 1) * 1650000 ≤ (1 + 5 * g) * (g + 1) * 700000 := by nlinarith
      exact Nat.mul_le_mul_right H_en (Nat.mul_le_mul_right (D ^ 2) hpoly)
    · have hD2 : 100 * D + 2 ≤ 102 * D ^ 2 := by nlinarith
      have hinner : 330000 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2 ≤ (g + 1) * 700000 * D ^ 2 := by
        have h1 : (330000 + 102 + g * 650000) * D ^ 2 ≤ (g + 1) * 700000 * D ^ 2 :=
          Nat.mul_le_mul_right (D ^ 2) (by omega)
        linarith
      calc (1 + 5 * g) * (330000 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en
          ≤ (1 + 5 * g) * ((g + 1) * 700000 * D ^ 2) * H_en :=
            Nat.mul_le_mul_right H_en (Nat.mul_le_mul_left _ hinner)
        _ = (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en := by ring

end SimpleOmega94.LocalConcStep11

open SimpleOmega94

theorem solution :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (11a) Fixed-universe `Fin S` 3-layer `(A_even, A_odd, B)` Frobenius departure motion `H(s)`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P e_b S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active : Finset (Fin S)) (v o_c : Fin S)
        (_hv : v ∈ active) (_ho : o_c ∈ active) (_hvo : v ≠ o_c)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_ho_seams : o_c ∉ seams) (_hv_seams : v ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let b : ℕ := p ^ e_b
      let active' : Finset (Fin S) := active.erase v
      let J_max : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin S → ℤ → K,
        ∀ (R R' : ℕ) (E_ev E_od E_B : Fin S → ℕ)
          (I_ev : ∀ u : Fin S, StrictPartPow R (E_ev u))
          (I_od : ∀ u : Fin S, StrictPartPow R (E_od u))
          (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
          (∀ u : Fin S, u ∉ active → E_ev u = 0 ∧ E_od u = 0 ∧ E_B u = 0) →
          (∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_ev w).1 sp, rfl⟩))) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_od w).1 sp, rfl⟩))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
          ∑ u ∈ active',
            let between : Finset (Fin S) :=
              if u < v then Finset.univ.filter (fun w : Fin S => u < w ∧ w < v)
              else Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u)
            let signH : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ between,
              (((∑ i ∈ (I_ev v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2) +
               ((∑ i ∈ (I_od v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2)))
            let B_cap : ℕ := Int.toNat
              ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u)
            signH *
            ∑ E'_ev : Fin (B_cap / P + 1),
              ∑ E'_od : Fin (B_cap / b + 1),
                ∑ E'_B : Fin (B_cap + 1),
                  if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                        (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                     E'_ev.1 % 2 = (E_ev u + E_ev v) % 2 ∧
                     E'_od.1 % 2 = (E_od u + E_od v) % 2 ∧
                     E'_B.1 % 2 = (E_B u + E_B v) % 2 then
                    w_res u (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                      (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ)) / 2) *
                    (∑ F_ev : StrictPartPow R E'_ev.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_ev v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
                          ⟨(I_ev u).1 sp, rfl⟩ ⟨(I_ev v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_ev w).1 sp, by simp [hw, hv']⟩)))) *
                    (∑ F_od : StrictPartPow R E'_od.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
                          ⟨(I_od u).1 sp, rfl⟩ ⟨(I_od v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_od w).1 sp, by simp [hw, hv']⟩)))) *
                    (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                      if ∀ r : Fin R',
                          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp' : Fin (2 * R'),
                          (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                            ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                        (∏ sp' : Fin (2 * R'),
                          pfaffianList (cauchyPairEntry ζ)
                            (cauchyVerts
                              (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                                else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                              (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                                else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                      else 0)
                  else 0) ∧
    -- (11b) Fixed-universe `Fin S` single-species `R` seam crossing + `K(t)` arrival motion
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (active : Finset (Fin S)) (e_arr o_c : Fin S)
        (_he : e_arr ∈ active) (_ho : o_c ∈ active) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_he_s : e_arr ∈ seams) (_ho_s : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (_hle : E_new + M_w ≤ E_old),
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow R (E_A u))
          (w_A : StrictPartPow R M_w),
          E_A e_arr = E_new →
          (∀ u : Fin S, u ∉ active → E_A u = 0) →
          (∑ a : StrictPartPow R E_old,
            (∏ sp : Fin R,
              (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                (∑ i ∈ w_A.1 sp, (2 * i + 1))
                (∑ i ∈ a.1 sp, (2 * i + 1))
                ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
          (∏ sp : Fin R,
            (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
          ∑ j : Fin (M_w + 1),
            if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
              ∑ u ∈ active,
                let symDiff : Finset (Fin S) :=
                  Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
                let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                  ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
                let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
                signK *
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                     E'_A.1 % 2 = (E_A u + j.1) % 2 then
                    w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow R j.1,
                      if ∀ sp : Fin R,
                          (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                        (∏ sp : Fin R,
                          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow R E'_A.1,
                          (∏ sp : Fin R,
                            (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                              (∑ i ∈ y.1 sp, (2 * i + 1))
                              (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                              ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                          (∏ sp : Fin R,
                            pfaffianList (cauchyPairEntry t)
                              (cauchyVerts
                                (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                                (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                  else ⟨(I_A w).1 sp, by simp [hw]⟩))))
                      else 0)
                  else 0
            else 0) ∧
    -- (11c) Fixed-universe `Fin S` single-species `R` zero-clearing `A_odd` seam elimination
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (activeO : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeO) (_ho : o_c ∈ activeO) (_hne : e_seam ≠ o_c)
        (R m_O E'_O : ℕ) (E_O : Fin S → ℕ),
        E_O e_seam = 0 →
        (∀ u : Fin S, u ∉ activeO → E_O u = 0) →
        let E_tot := ∑ u ∈ activeO, E_O u
        ∃ (oValid : Fin S → Fin (E_tot + 3 * m_O + 1) → Bool)
          (oCoeff : Fin S → Fin (E_tot + 3 * m_O + 1) → K),
          (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_O + 1)), oValid u e' = true →
            let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_O w
            u ∈ activeO.erase e_seam ∧
            E''_O e_seam = 0 ∧
            (∀ w : Fin S, w ∉ activeO → E''_O w = 0) ∧
            e'.1 % 2 = (E_O u + m_O) % 2 ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E''_O w) ≤
                E_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E_O w) + c_w * m_O)) ∧
          ∀ (I_O : ∀ u : Fin S, StrictPartPow R (E_O u))
            (w_O : StrictPartPow R m_O),
            (∑ F_O : StrictPartPow R E'_O,
              (∏ sp : Fin R,
                (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1))
                  (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R,
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_seam then ∑ i ∈ F_O.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_O.1 sp, by simp [hw]⟩
                      else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
            ∑ u ∈ activeO.erase e_seam,
              let symDiff : Finset (Fin S) :=
                Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u)
              let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                ((∑ i ∈ w_O.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_O w).1 sp, (2 * i + 1)) % 2))
              signO *
              ∑ e' : Fin (E_tot + 3 * m_O + 1),
                if oValid u e' = true then
                  oCoeff u e' *
                  (∑ F_out : StrictPartPow R e'.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_out.1 sp, (2 * i + 1))
                        (∑ i ∈ w_O.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_O u).1 sp, (2 * i + 1))
                        ⟨(I_O u).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_out.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry t)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_out.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_out.1 sp, by simp [hw]⟩
                            else ⟨(I_O w).1 sp, by simp [hw]⟩))))
                else 0) ∧
    -- (11d) Single-species chunk splitting + parity-defect sign identity + 3-layer potential bounds
    ((∀ (M_ch r₀ E : ℕ), 1 ≤ M_ch → 1 ≤ r₀ →
        ∃ eChunk :
          StrictPartPow (M_ch * r₀) E ≃
          Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
            ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1,
          ∀ (F : StrictPartPow (M_ch * r₀) E) (j : Fin M_ch) (sp : Fin r₀),
            ((eChunk F).2 j).1 sp =
              F.1 ⟨j.1 * r₀ + sp.1, by
                have hj := j.2; have hsp := sp.2
                calc j.1 * r₀ + sp.1 < j.1 * r₀ + r₀ := Nat.add_lt_add_left hsp _
                  _ = (j.1 + 1) * r₀ := by ring
                  _ ≤ M_ch * r₀ := Nat.mul_le_mul_right _ hj⟩) ∧
     (∀ a_ev a_od b_ev b_od : ℕ,
        (a_ev * b_ev + a_od * b_od) % 2 =
          (((a_ev + a_od) % 2) * b_od + a_od * ((b_ev + b_od) % 2) +
           ((a_ev + a_od) % 2) * ((b_ev + b_od) % 2)) % 2) ∧
     -- 3-layer `H(s)` single-step potential inequalities
     (∀ (P b H_en g s_cnt m_A m_O m_B E_ev_u E_od_u E_B_u E'_ev E'_od E'_B : ℕ),
        1 ≤ P → 1 ≤ b → 1 ≤ g → s_cnt ≤ g →
        let L_cut : ℕ := P * (m_A + H_en) + b * m_O + m_B + 1
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-1) →
          P * E'_ev + b * E'_od + E'_B ≤ P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B) ∧
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) +
              2 * (s_cnt * (L_cut - 1) : ℤ) →
          P * E'_ev + b * E'_od + E'_B ≤
            P * E_ev_u + b * E_od_u + E_B_u +
              (1 + 5 * g) * (P * (m_A + H_en) + b * m_O + m_B)) ∧
        (E_od_u = 0 → E_B_u = 0 →
          (P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-(L_cut : ℤ)) →
          E'_ev + m_A + 2 * H_en ≤ E_ev_u ∧
          P * E'_ev + b * E'_od + E'_B + P * (m_A + 2 * H_en) + b * m_O + m_B ≤ P * E_ev_u)) ∧
     -- 3-layer expiration `H(s)` bounds (killing all seams)
     (∀ (P b g s_cnt E_max m_A m_O m_B E_ev_e E'_ev E'_od E'_B : ℕ),
        1 ≤ P → 1 ≤ b → s_cnt ≤ g → E_ev_e ≤ E_max →
        let L_exp_3 : ℕ := P * (E_max + m_A + 1) + b * m_O + m_B + 1
        (¬ ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
              (P * (E_ev_e + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (-(L_exp_3 : ℤ)))) ∧
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (0 + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (s_cnt * (L_exp_3 - 1) : ℤ) →
          P * E'_ev + b * E'_od + E'_B ≤ (2 * g + 1) * (P * (E_max + m_A + 1) + b * m_O + m_B))) ∧
     -- Global expiration count, expiration energy, and per-cell `E_cell_cap` bounds
     (∀ (D g W T H_en N_cross N_exp : ℕ),
        1 ≤ g → 1 ≤ T → 4 * 10 ^ 10 ≤ D →
        T * N_cross ≤ 17688 * D * W →
        D ^ 4 * N_exp ≤ N_cross →
        N_exp ≤ W / (D * T) ∧
        T * (N_exp * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
        (2 * g + 1) * 1650000 * D ^ 2 * H_en ≤ (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en ∧
        (1 + 5 * g) * (330000 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤
          (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en)) := by
  exact ⟨LocalConcStep11.part11a_three_layer_H,
    LocalConcStep11.part11b_seam_cross_and_arrive,
    LocalConcStep11.part11c_seam_elim_odd_pure,
    ⟨LocalConcStep11.part11d_chunk_split,
     LocalConcStep11.part11d_parity_defect,
     LocalConcStep11.part11d_potential_bounds⟩⟩
