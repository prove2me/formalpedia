-- Prove2me | solution 1 for Helfgott.Farc_pointwise_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:56:22.152245+00:00
-- url     : https://prove2.me/submissions/96772cce-2cf0-4d94-a39b-54e671a614a5

-- OpenAI Codex for Barry Zhou. Transferring the exact integer cutoff.
import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_aa.hex_94.Thm_Helfgott_Farc_eq_book

namespace ArcCompare
open Finset Helfgott

private lemma nonneg (q : ℕ) (y : ℝ) : 0 ≤ Gq q y :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

-- Scale an active integer cutoff rather than substituting a continuous
-- endpoint. This preserves strict inequalities at the boundary of each arc.
private lemma floor_compare {δ₀ Q₀ Q x β : ℝ} (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q)
    (hx : 0 < x) {m : ℕ} (hm : m = mR δ₀ Q₀ x β) (hm0 : 0 < m)
    {q : ℕ} (hq : 0 < q) :
    Gq q (Q * m / (Q₀ * q)) ≤ Gq q ((mR δ₀ Q x β : ℝ) / q) := by
  have hp := zero_lt_one.trans_le hQ₀
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hQ := hp.trans_le hQQ
  have hactive : (m:ℝ)*|β| * x < δ₀*Q₀ := by
    exact Nat.findGreatest_of_ne_zero (P:=fun n : ℕ => (n:ℝ)*|β| * x < δ₀*Q₀)
      (n:=⌊2*Q₀⌋₊) hm.symm hm0.ne'
  have hm2 : (m:ℝ) ≤ 2*Q₀ := (Nat.le_floor_iff' hm0.ne').mp
    (by rw [hm,mR]; exact Nat.findGreatest_le _)
  unfold Gq
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  intro r hr
  obtain ⟨hr,hcop⟩ := mem_filter.mp hr
  obtain ⟨hr0,hr⟩ := mem_Icc.mp hr
  have hr' := (le_div_iff₀ (by positivity : 0 < Q₀ * q)).mp
    ((Nat.le_floor_iff' (show r ≠ 0 by omega)).mp hr)
  have hc : ((r*q:ℕ):ℝ) * Q₀ ≤ Q*m := by push_cast; linarith only [hr']
  have hbound : ((r*q:ℕ):ℝ) ≤ 2*Q := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,mul_le_mul_of_nonneg_left hm2 hQ.le]
  have hstrict : ((r*q:ℕ):ℝ) * |β| * x < δ₀*Q := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ |β| * x by positivity),
      mul_lt_mul_of_pos_left hactive hQ]
  have hh : r*q ≤ mR δ₀ Q x β :=
    Nat.le_findGreatest (P:=fun n : ℕ => (n:ℝ)*|β| * x < δ₀*Q) (Nat.le_floor hbound) hstrict
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr0,Nat.le_floor ?_⟩,hcop⟩
  rw [le_div_iff₀ hq']
  exact_mod_cast hh

lemma bound {δ₀ Q₀ Q x β C : ℝ} (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (q : ℕ) (hq : 1 ≤ q) (he : Even q) :
    Gq q ((mR δ₀ Q₀ x β : ℝ) / q) ≤ C * Gq q ((mR δ₀ Q x β : ℝ) / q) := by
  let m := mR δ₀ Q₀ x β
  have hp := zero_lt_one.trans_le hQ₀
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  by_cases ha : q ≤ m
  · have hm0 : 0 < m := hq.trans ha
    have hm' : (0:ℝ) < m := by exact_mod_cast hm0
    have hmq : (q:ℝ) ≤ m := by exact_mod_cast ha
    have hm2 : (m:ℝ) ≤ 2*Q₀ := (Nat.le_floor_iff' hm0.ne').mp (Nat.findGreatest_le
      (P:=fun n : ℕ => (n:ℝ)*|β| * x < δ₀*Q₀) _)
    let s := 2 * Q₀ / m
    have h := hC q hq he (hmq.trans hm2) s ((le_div_iff₀ hm').mpr (by simpa using hm2))
      (div_le_div_of_nonneg_left (by positivity) hq' hmq)
    have e₀ : 2 * Q₀ / (s*q) = (m:ℝ)/q := by unfold s; field_simp
    have e : 2 * Q / (s*q) = Q*m/(Q₀*q) := by unfold s; field_simp
    rw [e₀,e] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (floor_compare hQ₀ hQQ hx (δ₀:=δ₀) (β:=β) (m:=m) rfl hm0 hq) hC0)
  · have hlt : (m:ℝ) < q := by exact_mod_cast lt_of_not_ge ha
    have hz : Gq q ((m:ℝ) / q) = 0 := by
      unfold Gq
      refine sum_eq_zero fun r hr => ?_
      obtain ⟨hr1,hr2⟩ := mem_Icc.mp (mem_filter.mp hr).1
      have h1 := (Nat.le_floor_iff' (by decide : (1:ℕ) ≠ 0)).mp (hr1.trans hr2)
      rw [Nat.cast_one,le_div_iff₀ hq',one_mul] at h1
      exact (hlt.not_ge h1).elim
    exact hz.trans_le (mul_nonneg hC0 (nonneg _ _))

end ArcCompare

open Helfgott Finset

theorem solution {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (hqL₀ : ∀ q ∈ Qset Q₀, q ∣ L) (hqL : ∀ q ∈ Qset Q, q ∣ L) (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by
  rw [Farc_eq_book hx hqL₀ ha hcop,Farc_eq_book hx hqL ha hcop,mul_sum]
  refine sum_le_sum fun Ψ _ => ?_
  let c := Ψ.conductor
  have hc : 0 < c := Nat.pos_of_ne_zero Ψ.conductor_ne_zero
  have hq : 1 ≤ qt c := by unfold qt; split <;> omega
  have he : Even (qt c) := by
    unfold qt
    split
    · assumption
    · exact even_two_mul c
  have hkap : 0 ≤ kap c := by unfold kap; split <;> norm_num
  have hh := ArcCompare.bound (δ₀:=δ₀) (β:=β) hx hQ₀ hQQ hC0 hC _ hq he
  have hw := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ‖Schar Ψ⁻¹ a β‖ ^ 2 * ((c:ℝ) / c.totient * kap c) by positivity)
  simp only [c] at hw
  linarith only [hw]
