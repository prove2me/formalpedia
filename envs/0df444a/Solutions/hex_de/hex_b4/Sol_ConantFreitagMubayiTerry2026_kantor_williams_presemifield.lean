-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.kantor_williams_presemifield
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:20:45.796643+00:00
-- url     : https://prove2.me/submissions/d99d7a48-9df8-4f40-8d87-7badce60d07f

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026.KW

open ConantFreitagMubayiTerry2026

/-- The purely algebraic core of the Kantor-Williams argument. -/
lemma abstract_nzd {F : Type} [Field F] [CharP F 2] {t : ℕ} (K : Fin t → Subfield F)
    (hK : Monotone K) (τ : Fin t → F →+ F)
    (hmem : ∀ i u, τ i u ∈ K i)
    (hlin : ∀ i a u, a ∈ K i → τ i (a * u) = a * τ i u)
    (hfix : ∀ i a, a ∈ K i → τ i a = a)
    (htow : ∀ i j u, i ≤ j → τ i (τ j u) = τ i u)
    (hsq : ∀ i u, τ i (u ^ 2) = τ i u ^ 2)
    (w : Fin t → F) (z : F)
    (hz : z ^ 2 + ∑ i, (z * τ i (w i) + w i * τ i z) = 0) : z = 0 := by
  have h2 : ∀ a : F, a + a = 0 := CharTwo.add_self_eq_zero
  -- Step 1: every trace of `z` vanishes
  have step1 : ∀ n (hn : n < t), τ ⟨n, hn⟩ z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨j, hj⟩ : ∃ j : Fin t, j = ⟨n, hn⟩ := ⟨_, rfl⟩
      have hjn : j.1 = n := by rw [hj]
      rw [← hj]
      have ih' : ∀ i : Fin t, i < j → τ i z = 0 := fun i hi =>
        ih i.1 (by rw [Fin.lt_def] at hi; omega) i.2
      have key : τ j z ^ 2 + (∑ i, if i < j then τ i (w i) else 0) * τ j z = 0 := by
        have h := congrArg (τ j) hz
        rw [map_add, map_sum, map_zero, hsq] at h
        refine Eq.trans ?_ h
        rw [Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hij
        · have e1 : τ j (z * τ i (w i)) = τ i (w i) * τ j z := by
            rw [mul_comm]; exact hlin j _ _ (hK hij.le (hmem i _))
          rw [ih' i hij, mul_zero, add_zero, e1]
        · have hji : j ≤ i := not_lt.mp hij
          have e1 : τ i (z * τ i (w i)) = τ i (w i) * τ i z := by
            rw [mul_comm]; exact hlin i _ _ (hmem i _)
          have e2 : τ i (w i * τ i z) = τ i (w i) * τ i z := by
            rw [mul_comm, hlin i _ _ (hmem i _), mul_comm]
          have e3 : τ i (z * τ i (w i) + w i * τ i z) = 0 := by
            rw [map_add, e1, e2, h2]
          rw [zero_mul, ← htow j i _ hji, e3, map_zero]
      by_contra hT
      have hTc : τ j z = -(∑ i, if i < j then τ i (w i) else 0) := by
        have : τ j z * (τ j z + ∑ i, if i < j then τ i (w i) else 0) = 0 := by
          have e : τ j z * (τ j z + ∑ i, if i < j then τ i (w i) else 0) =
              τ j z ^ 2 + (∑ i, if i < j then τ i (w i) else 0) * τ j z := by ring
          rw [e, key]
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hT
        · exact eq_neg_of_add_eq_zero_left h0
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · apply hT
        rw [hTc, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        intro hlt
        rw [Fin.lt_def] at hlt
        omega
      · have hn' : n - 1 < t := by omega
        obtain ⟨j', hj'⟩ : ∃ j' : Fin t, j' = ⟨n - 1, hn'⟩ := ⟨_, rfl⟩
        have hj'n : j'.1 = n - 1 := by rw [hj']
        have hj'j : j' < j := by rw [Fin.lt_def]; omega
        have hcmem : (∑ i, if i < j then τ i (w i) else 0) ∈ K j' := by
          apply sum_mem
          intro i _
          split_ifs with hij
          · have hle : i ≤ j' := by
              rw [Fin.lt_def] at hij
              rw [Fin.le_def]; omega
            exact hK hle (hmem i _)
          · exact zero_mem _
        have hTmem : τ j z ∈ K j' := by rw [hTc]; exact neg_mem hcmem
        have e : τ j' z = τ j z := by
          rw [← htow j' j z hj'j.le]; exact hfix j' _ hTmem
        apply hT
        rw [← e]
        exact ih' j' hj'j
  have step1' : ∀ i, τ i z = 0 := fun i => step1 i.1 i.2
  -- Step 2: `z` lies in the largest subfield and is fixed by its trace
  have hz' : z ^ 2 + z * ∑ i, τ i (w i) = 0 := by
    refine Eq.trans ?_ hz
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step1' i, mul_zero, add_zero]
  by_contra hz0
  have hzC : z = -(∑ i, τ i (w i)) := by
    have : z * (z + ∑ i, τ i (w i)) = 0 := by
      have e : z * (z + ∑ i, τ i (w i)) = z ^ 2 + z * ∑ i, τ i (w i) := by ring
      rw [e, hz']
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hz0
    · exact eq_neg_of_add_eq_zero_left h0
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    apply hz0
    rw [hzC, Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
  · obtain ⟨m, hm⟩ : ∃ m : Fin t, m = ⟨t - 1, by omega⟩ := ⟨_, rfl⟩
    have hmt : m.1 = t - 1 := by rw [hm]
    have hzmem : z ∈ K m := by
      rw [hzC]
      apply neg_mem
      apply sum_mem
      intro i _
      have hle : i ≤ m := by
        rw [Fin.le_def]
        have := i.2
        omega
      exact hK hle (hmem i _)
    apply hz0
    rw [← hfix m z hzmem]
    exact step1' m

section traces

variable {F : Type} [Field F] [Finite F]

/-- The trace `F → A`, viewed as an additive endomorphism of `F`. -/
noncomputable def tr (A : Subfield F) : F →+ F :=
  (A.subtype : A →+ F).comp ((Algebra.trace A F : F →ₗ[A] A) : F →+ A)

omit [Finite F] in
lemma tr_apply (A : Subfield F) (u : F) : tr A u = ((Algebra.trace A F u : A) : F) := rfl

omit [Finite F] in
lemma tr_mem (A : Subfield F) (u : F) : tr A u ∈ A := (Algebra.trace A F u).2

lemma tr_lin (A : Subfield F) {a : F} (ha : a ∈ A) (u : F) : tr A (a * u) = a * tr A u := by
  have h1 : a * u = (⟨a, ha⟩ : A) • u := rfl
  rw [tr_apply, h1, map_smul]
  rfl

omit [Finite F] in
lemma odd_nsmul [CharP F 2] {n : ℕ} (hn : Odd n) (a : F) : n • a = a := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_smul, mul_smul, one_smul, two_nsmul, CharTwo.add_self_eq_zero, zero_add]

lemma tr_fix [CharP F 2] (A : Subfield F) (hodd : Odd (Module.finrank A F)) {a : F}
    (ha : a ∈ A) : tr A a = a := by
  have h1 : Algebra.trace A F a = Module.finrank A F • (⟨a, ha⟩ : A) :=
    Algebra.trace_algebraMap (⟨a, ha⟩ : A)
  rw [tr_apply, h1]
  have h2 : ((Module.finrank A F • (⟨a, ha⟩ : A) : A) : F) = Module.finrank A F • a := by
    simp
  rw [h2, odd_nsmul hodd]

lemma tr_sq [CharP F 2] (A : Subfield F) (u : F) : tr A (u ^ 2) = tr A u ^ 2 := by
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow A F u
  have h2 := FiniteField.algebraMap_trace_eq_sum_pow A F (u ^ 2)
  have e1 : tr A u = ∑ i ∈ Finset.range (Module.finrank A F), u ^ (Nat.card A ^ i) := h1
  have e2 : tr A (u ^ 2) = ∑ i ∈ Finset.range (Module.finrank A F), (u ^ 2) ^ (Nat.card A ^ i) :=
    h2
  rw [e1, e2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sum_pow_char 2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma odd_of_le {A B : Subfield F} (hAB : A ≤ B) (h : Odd (Module.finrank A F)) :
    Odd (Module.finrank B F) := by
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have := Module.finrank_mul_finrank A B F
  rw [← this] at h
  exact (Nat.odd_mul.mp h).2

lemma tr_tr [CharP F 2] {A B : Subfield F} (hAB : A ≤ B) (hodd : Odd (Module.finrank B F))
    (u : F) : tr A (tr B u) = tr A u := by
  let _ : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have h1 : Algebra.trace A B (Algebra.trace B F u) = Algebra.trace A F u :=
    Algebra.trace_trace u
  have h2 : Algebra.trace A F ((Algebra.trace B F u : B) : F) =
      Module.finrank B F • Algebra.trace A F u := by
    rw [← Algebra.trace_trace (S := B),
      show ((Algebra.trace B F u : B) : F) = algebraMap B F (Algebra.trace B F u) from rfl,
      Algebra.trace_algebraMap, map_nsmul, h1]
  simp only [tr_apply]
  rw [h2]
  have h3 : ((Module.finrank B F • Algebra.trace A F u : A) : F) =
      Module.finrank B F • ((Algebra.trace A F u : A) : F) := by
    simp
  rw [h3, odd_nsmul hodd]

end traces

theorem kwMul_add_left' {F : Type} [Field F] {t : ℕ} (K : Fin t → Subfield F) (ω : Fin t → F)
    (x x' y : F) : kwMul K ω (x + x') y = kwMul K ω x y + kwMul K ω x' y := by
  simp only [kwMul, mul_add, add_mul, map_add, Subfield.coe_add, Finset.sum_add_distrib]
  ring

theorem kwMul_add_right' {F : Type} [Field F] [CharP F 2] {t : ℕ} (K : Fin t → Subfield F)
    (ω : Fin t → F) (x y y' : F) : kwMul K ω x (y + y') = kwMul K ω x y + kwMul K ω x y' := by
  have h2 : (y + y') ^ 2 = y ^ 2 + y' ^ 2 := CharTwo.add_sq y y'
  simp only [kwMul, h2, mul_add, add_mul, map_add, Subfield.coe_add, Finset.sum_add_distrib]
  ring

theorem kantor_williams_presemifield' {F : Type} [Field F] [Fintype F] [CharP F 2] {t : ℕ}
    (K : Fin t → Subfield F) (ω : Fin t → F) (hK : StrictMono K)
    (hodd : ∀ h : 0 < t, Odd (Module.finrank (K ⟨0, h⟩) F)) :
    IsPresemifieldMul (kwMul K ω) := by
  refine ⟨kwMul_add_left' K ω, fun x y y' => kwMul_add_right' K ω x y y', ?_⟩
  intro x y hxy
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hoddi : ∀ i, Odd (Module.finrank (K i) F) := fun i =>
    odd_of_le (hK.monotone (show (⟨0, by have := i.2; omega⟩ : Fin t) ≤ i from Nat.zero_le _))
      (hodd (by have := i.2; omega))
  have hz : (x * y) ^ 2 + ∑ i, ((x * y) * tr (K i) (ω i * x) + (ω i * x) * tr (K i) (x * y))
      = 0 := by
    have h0 : x * kwMul K ω x y = 0 := by rw [hxy, mul_zero]
    refine Eq.trans ?_ h0
    unfold kwMul
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [tr_apply]
      ring
  have hzero := abstract_nzd K hK.monotone (fun i => tr (K i)) (fun i u => tr_mem _ u)
    (fun i a u ha => tr_lin _ ha u) (fun i a ha => tr_fix _ (hoddi i) ha)
    (fun i j u hij => tr_tr (hK.monotone hij) (hoddi j) u) (fun i u => tr_sq _ u)
    (fun i => ω i * x) (x * y) hz
  exact mul_ne_zero hx hy hzero

end ConantFreitagMubayiTerry2026.KW

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {F : Type} [Field F] [Fintype F] [CharP F 2] {t : ℕ}
    (K : Fin t → Subfield F) (ω : Fin t → F) (hK : StrictMono K)
    (htop : ∀ h : 0 < t, K ⟨t - 1, by omega⟩ < ⊤)
    (hodd : ∀ h : 0 < t, Odd (Module.finrank (K ⟨0, h⟩) F)) :
    IsPresemifieldMul (kwMul K ω) :=
  KW.kantor_williams_presemifield' K ω hK hodd
