-- Prove2me | solution 1 for CollectiveDFS.exchange_last_two
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:47:21.353861+00:00
-- url     : https://prove2.me/submissions/beae7f30-3d3c-4cf6-819d-a69b3e7240ef

import Mathlib
import Definitions.hex_91.hex_fa.Def_CollectiveDFS_exchange
import Definitions.hex_99.hex_d5.Def_CollectiveDFS_LegalM
import Definitions.hex_1e.hex_2e.Def_CollectiveDFS_IsPath
import Definitions.hex_55.hex_83.Def_CollectiveDFS_pathSpace
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective
import Theorems.hex_4b.hex_82.Thm_CollectiveDFS_casimir_eq_exchange
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis

open QAlgorithms CollectiveDFS
open scoped Matrix

namespace ExchangeLastTwoAux

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (M * N) ψ = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext x
  simp

private lemma exchange_comm_wires {n : ℕ} (a b : Fin n) : exchange a b = exchange b a := by
  ext x y
  simp [exchange, Equiv.swap_comm]

private lemma exchange_isHermitian {n : ℕ} (a b : Fin n) : (exchange a b).IsHermitian := by
  change (exchange a b)ᴴ = exchange a b
  ext x y
  simp only [Matrix.conjTranspose_apply, exchange, Matrix.of_apply]
  have hiff : (y = x ∘ Equiv.swap a b) ↔ (x = y ∘ Equiv.swap a b) := by
    constructor <;> intro h <;> subst h <;> ext i <;> simp
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]

private lemma exchange_mul_left {n : ℕ} (a b : Fin n) (M : Matrix (Qubits n) (Qubits n) ℂ)
    (x y : Qubits n) :
    (exchange a b * M) x y = M (x ∘ Equiv.swap a b) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ Equiv.swap a b)]
  · have h : x = (x ∘ Equiv.swap a b) ∘ Equiv.swap a b := by ext i; simp
    simp only [exchange, Matrix.of_apply, if_pos h, one_mul]
  · intro z _ hz
    have hne : x ≠ z ∘ Equiv.swap a b := by intro h; apply hz; subst h; ext i; simp
    simp only [exchange, Matrix.of_apply, if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exchange_mul_right {n : ℕ} (a b : Fin n) (M : Matrix (Qubits n) (Qubits n) ℂ)
    (x y : Qubits n) :
    (M * exchange a b) x y = M x (y ∘ Equiv.swap a b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ Equiv.swap a b)]
  · simp [exchange]
  · intro z _ hz
    simp only [exchange, Matrix.of_apply, if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exchange_mul_self {n : ℕ} (a b : Fin n) : exchange a b * exchange a b = 1 := by
  ext x y
  rw [exchange_mul_left, Matrix.one_apply]
  have hiff : (x ∘ Equiv.swap a b = y ∘ Equiv.swap a b) ↔ x = y := by
    constructor
    · intro h; ext i; have := congrFun h (Equiv.swap a b i); simpa using this
    · intro h; subst h; rfl
  simp only [exchange, Matrix.of_apply]
  by_cases h : x = y
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

private lemma exchange_commute_disjoint {n : ℕ} (a b u v : Fin n)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    Commute (exchange a b) (exchange u v) := by
  change exchange a b * exchange u v = exchange u v * exchange a b
  ext x y
  rw [exchange_mul_left, exchange_mul_right]
  have hswap : ∀ t : Fin n, Equiv.swap u v (Equiv.swap a b t) = Equiv.swap a b (Equiv.swap u v t) := by
    intro t
    by_cases hta : t = a
    · subst hta; simp [Equiv.swap_apply_of_ne_of_ne, hau, hav, hbu, hbv]
    · by_cases htb : t = b
      · subst htb; simp [Equiv.swap_apply_of_ne_of_ne, hau, hav, hbu, hbv]
      · by_cases htu : t = u
        · subst htu; simp [Equiv.swap_apply_of_ne_of_ne, hau.symm, hbu.symm, hav.symm, hbv.symm]
        · by_cases htv : t = v
          · subst htv; simp [Equiv.swap_apply_of_ne_of_ne, hau.symm, hbu.symm, hav.symm, hbv.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne, hta, htb, htu, htv]
  have hiff : (x ∘ Equiv.swap a b = y ∘ Equiv.swap u v) ↔
      (x = (y ∘ Equiv.swap a b) ∘ Equiv.swap u v) := by
    constructor
    · intro h; ext t
      have := congrFun h (Equiv.swap a b t)
      simpa [Function.comp_apply, hswap] using this
    · intro h; subst h; ext t
      simp [Function.comp_apply, hswap]
  simp only [exchange, Matrix.of_apply]
  by_cases h : x ∘ Equiv.swap a b = y ∘ Equiv.swap u v
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]

private lemma exchange_conj_exchange {n : ℕ} (i a b : Fin n)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    exchange a b * exchange i a * exchange a b = exchange i b := by
  ext x y
  rw [Matrix.mul_assoc, exchange_mul_left, exchange_mul_right]
  have hswap : ∀ t : Fin n, Equiv.swap a b (Equiv.swap i a (Equiv.swap a b t)) = Equiv.swap i b t := by
    intro t
    by_cases hti : t = i
    · subst hti; simp [Equiv.swap_apply_of_ne_of_ne, hia, hib]
    · by_cases htb : t = b
      · subst htb; simp [Equiv.swap_apply_of_ne_of_ne, hia, hib]
      · by_cases hta : t = a
        · subst hta
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hib.symm hab.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hti htb]
        · simp [Equiv.swap_apply_of_ne_of_ne, hti, hta, htb]
  have hiff : (x ∘ Equiv.swap a b = (y ∘ Equiv.swap a b) ∘ Equiv.swap i a) ↔
      (x = y ∘ Equiv.swap i b) := by
    constructor
    · intro h; ext t
      have := congrFun h (Equiv.swap a b t)
      simpa [Function.comp_apply, hswap] using this
    · intro h; subst h; ext t
      simp [Function.comp_apply, ← hswap]
  simp only [exchange, Matrix.of_apply]
  by_cases h : x = y ∘ Equiv.swap i b
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

private lemma partialCasimir_isHermitian (n k : ℕ) : (partialCasimir n k).IsHermitian := by
  change (partialCasimir n k)ᴴ = partialCasimir n k
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [CollectiveDFS.casimir_eq_exchange n k hk.1 hk.2, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum]
    have h1 : star ((k : ℂ) * (1 - (k : ℂ) / 4)) = (k : ℂ) * (1 - (k : ℂ) / 4) := by simp
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [h1, h2]
    congr 2
    refine Finset.sum_congr rfl fun q _ => exchange_isHermitian q.1 q.2
  · rw [partialCasimir, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hS : (partialS n k α).IsHermitian := by
      change (partialS n k α)ᴴ = partialS n k α
      rw [partialS, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : (pauli α).IsHermitian := by
        fin_cases α <;>
        · change (pauli _)ᴴ = pauli _
          ext x y; cases x <;> cases y <;> simp [pauli, pauliX, pauliY, pauliZ]
      ext x y
      simp only [onWire, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hiff : (∀ t, t ≠ i → y t = x t) ↔ (∀ t, t ≠ i → x t = y t) := by
        constructor <;> intro h t ht <;> exact (h t ht).symm
      by_cases h : ∀ t, t ≠ i → x t = y t
      · rw [if_pos (hiff.mpr h), if_pos h]
        have := congrFun (congrFun hp (x i)) (y i)
        simpa [Matrix.conjTranspose_apply] using this
      · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]
    rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hS.eq]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [h12]

private lemma casimirEigenspace_ortho (n k j1 j2 : ℕ) (hne : j1 ≠ j2) :
    casimirEigenspace n k j1 ⟂ casimirEigenspace n k j2 := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have h1 : Matrix.toEuclideanLin (partialCasimir n k) u =
      (((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1)) • u := by
    simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hu
    exact hu
  have h2 : Matrix.toEuclideanLin (partialCasimir n k) v =
      (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
    simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hv
    exact hv
  have hsymm : inner ℂ (Matrix.toEuclideanLin (partialCasimir n k) u) v =
      inner ℂ u (Matrix.toEuclideanLin (partialCasimir n k) v) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      (partialCasimir_isHermitian n k).eq]
  rw [h1, h2, inner_smul_left, inner_smul_right] at hsymm
  have hconj : (starRingEnd ℂ) (((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1)) =
      ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) := by
    have : ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) = ((((j1 : ℝ) / 2) * ((j1 : ℝ) / 2 + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.conj_ofReal]
  rw [hconj] at hsymm
  have hne_val : ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) ≠ ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) := by
    intro heq
    have hcast : ((((j1 : ℝ) / 2) * ((j1 : ℝ) / 2 + 1) : ℝ) : ℂ) =
        ((((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) : ℝ) : ℂ) := by
      push_cast; exact heq
    have hre : ((j1 : ℝ) / 2) * ((j1 : ℝ) / 2 + 1) = ((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) :=
      Complex.ofReal_injective hcast
    have hprod : ((j1 : ℝ) - (j2 : ℝ)) * ((j1 : ℝ) + (j2 : ℝ) + 2) = 0 := by linarith
    have hpos : (0 : ℝ) < (j1 : ℝ) + (j2 : ℝ) + 2 := by positivity
    have hsub : (j1 : ℝ) - (j2 : ℝ) = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos)
    have : (j1 : ℝ) = (j2 : ℝ) := sub_eq_zero.mp hsub
    exact hne (by exact_mod_cast this)
  have hdiff : (((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) - ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) *
      inner ℂ u v = 0 := by
    linear_combination hsymm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_val)

private lemma commute_exchange_last_two_casimir (n k : ℕ) (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) :
    Commute (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) (partialCasimir n k) := by
  rw [CollectiveDFS.casimir_eq_exchange n k hk1 (by omega)]
  refine Commute.add_right (Commute.smul_right (Commute.one_right _) _)
    (Commute.smul_right (Commute.sum_right _ _ _ fun q hq => ?_) _)
  have hq' := (Finset.mem_filter.mp hq).2
  refine exchange_commute_disjoint _ _ q.1 q.2 ?_ ?_ ?_ ?_ <;>
    intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

private lemma maps_casimirEigenspace_of_commute {n k j2 : ℕ}
    (M : Matrix (Qubits n) (Qubits n) ℂ) (hcomm : Commute M (partialCasimir n k))
    (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ψ ∈ casimirEigenspace n k j2) :
    Matrix.toEuclideanLin M ψ ∈ casimirEigenspace n k j2 := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hψ ⊢
  rw [← toEuclideanLin_mul_apply, ← hcomm.eq, toEuclideanLin_mul_apply, hψ, map_smul]

private lemma master_identity (n : ℕ) (hn : 3 ≤ n) :
    let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let E := exchange a b
    let A := partialCasimir n (n - 1) - partialCasimir n (n - 2) -
      (3 / 4 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ)
    E + A + E * A * E = partialCasimir n n - partialCasimir n (n - 2) - 1 := by
  intro a b E A
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let P : ℕ → Finset (Fin n × Fin n) := fun k =>
    Finset.univ.filter (fun q : Fin n × Fin n => (q.1 : ℕ) < k ∧ (q.2 : ℕ) < k ∧ q.1 ≠ q.2)
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - 2)
  let Sa : Matrix (Qubits n) (Qubits n) ℂ := ∑ i ∈ I, exchange i a
  let Sb : Matrix (Qubits n) (Qubits n) ℂ := ∑ i ∈ I, exchange i b
  have hP_sub1 : P (n - 2) ⊆ P (n - 1) := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨by omega, by omega, hq.2.2⟩
  have hP_sub2 : P (n - 1) ⊆ P n := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨by omega, by omega, hq.2.2⟩
  have hdiff1 : P (n - 1) \ P (n - 2) = I.image (fun i => (i, a)) ∪ I.image (fun i => (a, i)) := by
    ext ⟨u, v⟩
    simp only [P, I, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, huv⟩, hnot⟩
      by_cases hu2 : (u : ℕ) < n - 2
      · have hv2 : ¬ (v : ℕ) < n - 2 := fun hc => hnot ⟨hu2, hc, huv⟩
        have hva : v = a := Fin.ext (by dsimp [a]; omega)
        exact Or.inl ⟨u, hu2, rfl, hva.symm⟩
      · have hua : u = a := Fin.ext (by dsimp [a]; omega)
        have hv2 : (v : ℕ) < n - 2 := by
          by_contra h
          have hva : v = a := Fin.ext (by dsimp [a]; omega)
          exact huv (hua.trans hva.symm)
        exact Or.inr ⟨v, hv2, hua.symm, rfl⟩
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · refine ⟨⟨by omega, by dsimp [a]; omega,
          fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega⟩, ?_⟩
        rintro ⟨_, h2, _⟩; dsimp [a] at h2; omega
      · refine ⟨⟨by dsimp [a]; omega, by omega,
          fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega⟩, ?_⟩
        rintro ⟨h1, _, _⟩; dsimp [a] at h1; omega
  have hdisj1 : Disjoint (I.image (fun i => (i, a))) (I.image (fun i => (a, i))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hia : i = a := (Prod.mk.inj hj).1.symm
    have := congrArg Fin.val hia
    dsimp [a] at this; omega
  have hsum1 : (∑ q ∈ P (n - 1), exchange q.1 q.2) - (∑ q ∈ P (n - 2), exchange q.1 q.2) =
      (2 : ℂ) • Sa := by
    rw [← Finset.sum_sdiff hP_sub1, add_sub_cancel_right, hdiff1, Finset.sum_union hdisj1,
      Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1),
      Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    dsimp only
    have hcomm : ∑ i ∈ I, exchange a i = Sa :=
      Finset.sum_congr rfl fun i _ => exchange_comm_wires a i
    rw [hcomm, two_smul]
  have hdiff2 : P n \ P (n - 1) =
      (I.image (fun i => (i, b)) ∪ I.image (fun i => (b, i))) ∪ {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [P, I, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, huv⟩, hnot⟩
      by_cases hu1 : (u : ℕ) < n - 1
      · have hv1 : ¬ (v : ℕ) < n - 1 := fun hc => hnot ⟨hu1, hc, huv⟩
        have hvb : v = b := Fin.ext (by dsimp [b]; omega)
        by_cases hu2 : (u : ℕ) < n - 2
        · exact Or.inl (Or.inl ⟨u, hu2, rfl, hvb.symm⟩)
        · have hua : u = a := Fin.ext (by dsimp [a]; omega)
          exact Or.inr (Or.inl ⟨hua, hvb⟩)
      · have hub : u = b := Fin.ext (by dsimp [b]; omega)
        have hv1 : (v : ℕ) < n - 1 := by
          by_contra h
          have hvb : v = b := Fin.ext (by dsimp [b]; omega)
          exact huv (hub.trans hvb.symm)
        by_cases hv2 : (v : ℕ) < n - 2
        · exact Or.inl (Or.inr ⟨v, hv2, hub.symm, rfl⟩)
        · have hva : v = a := Fin.ext (by dsimp [a]; omega)
          exact Or.inr (Or.inr ⟨hub, hva⟩)
    · rintro ((⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · refine ⟨⟨by omega, by dsimp [b]; omega,
          fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega⟩, ?_⟩
        rintro ⟨_, h2, _⟩; dsimp [b] at h2; omega
      · refine ⟨⟨by dsimp [b]; omega, by omega,
          fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega⟩, ?_⟩
        rintro ⟨h1, _, _⟩; dsimp [b] at h1; omega
      · refine ⟨⟨by dsimp [a]; omega, by dsimp [b]; omega, hab⟩, ?_⟩
        rintro ⟨_, h2, _⟩; dsimp [b] at h2; omega
      · refine ⟨⟨by dsimp [b]; omega, by dsimp [a]; omega, hab.symm⟩, ?_⟩
        rintro ⟨h1, _, _⟩; dsimp [b] at h1; omega
  have hdisj2a : Disjoint (I.image (fun i => (i, b))) (I.image (fun i => (b, i))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hib : i = b := (Prod.mk.inj hj).1.symm
    have := congrArg Fin.val hib
    dsimp [b] at this; omega
  have hdisj2b : Disjoint (I.image (fun i => (i, b)) ∪ I.image (fun i => (b, i))) {(a, b), (b, a)} := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      have hi' := (Finset.mem_filter.mp hi).2 <;>
      rcases h2 with h | h <;>
      have h1 := congrArg Fin.val (Prod.mk.inj h).1 <;>
      have h2 := congrArg Fin.val (Prod.mk.inj h).2 <;>
      dsimp [a, b] at h1 h2 <;> omega
  have hsum2 : (∑ q ∈ P n, exchange q.1 q.2) - (∑ q ∈ P (n - 1), exchange q.1 q.2) =
      (2 : ℂ) • Sb + (2 : ℂ) • E := by
    rw [← Finset.sum_sdiff hP_sub2, add_sub_cancel_right, hdiff2, Finset.sum_union hdisj2b,
      Finset.sum_union hdisj2a,
      Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1),
      Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    dsimp only
    have hcomm : ∑ i ∈ I, exchange b i = Sb :=
      Finset.sum_congr rfl fun i _ => exchange_comm_wires b i
    have hpair : ∑ q ∈ ({(a, b), (b, a)} : Finset (Fin n × Fin n)), exchange q.1 q.2 = (2 : ℂ) • E := by
      have hne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
      rw [Finset.sum_pair hne, exchange_comm_wires b a, two_smul]
    rw [hcomm, hpair]
    change Sb + Sb + (2 : ℂ) • E = (2 : ℂ) • Sb + (2 : ℂ) • E
    congr 1
    exact (two_smul ℂ Sb).symm
  have hA_eq : A = (1 - (n : ℂ) / 2) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + Sa := by
    dsimp only [A]
    rw [CollectiveDFS.casimir_eq_exchange n (n - 1) (by omega) (by omega),
      CollectiveDFS.casimir_eq_exchange n (n - 2) (by omega) (by omega)]
    have hcast1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hcast2 : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsub_sum :
        (1 / 2 : ℂ) • ∑ q ∈ P (n - 1), exchange q.1 q.2 -
        (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2 = Sa := by
      rw [← smul_sub, hsum1, smul_smul]; norm_num
    have hcoef : ((n : ℂ) - 1) * (1 - ((n : ℂ) - 1) / 4) -
        ((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4) - 3 / 4 = 1 - (n : ℂ) / 2 := by ring
    change (((n - 1 : ℕ) : ℂ) * (1 - ((n - 1 : ℕ) : ℂ) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
        (1 / 2 : ℂ) • ∑ q ∈ P (n - 1), exchange q.1 q.2 -
        ((((n - 2 : ℕ) : ℂ) * (1 - ((n - 2 : ℕ) : ℂ) / 4)) • 1 +
          (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) - (3 / 4 : ℂ) • 1 =
      (1 - (n : ℂ) / 2) • 1 + Sa
    rw [hcast1, hcast2]
    calc
      (((n : ℂ) - 1) * (1 - ((n : ℂ) - 1) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
          (1 / 2 : ℂ) • ∑ q ∈ P (n - 1), exchange q.1 q.2 -
          ((((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4)) • 1 +
            (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) - (3 / 4 : ℂ) • 1
          = ((((n : ℂ) - 1) * (1 - ((n : ℂ) - 1) / 4) -
              ((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4) - 3 / 4) • 1) +
            ((1 / 2 : ℂ) • ∑ q ∈ P (n - 1), exchange q.1 q.2 -
              (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) := by
            simp only [sub_smul]; abel
      _ = (1 - (n : ℂ) / 2) • 1 + Sa := by rw [hcoef, hsub_sum]
  have hEAE : E * A * E = (1 - (n : ℂ) / 2) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + Sb := by
    rw [hA_eq, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, exchange_mul_self]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hia : i ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
    have hib : i ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
    exact exchange_conj_exchange i a b hia hib hab
  have hrhs : partialCasimir n n - partialCasimir n (n - 2) - 1 =
      (2 - (n : ℂ)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + Sa + Sb + E := by
    rw [CollectiveDFS.casimir_eq_exchange n n (by omega) (le_refl n),
      CollectiveDFS.casimir_eq_exchange n (n - 2) (by omega) (by omega)]
    have hcast2 : ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsub_sum :
        (1 / 2 : ℂ) • ∑ q ∈ P n, exchange q.1 q.2 -
        (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2 = Sa + Sb + E := by
      have htot : (∑ q ∈ P n, exchange q.1 q.2) - (∑ q ∈ P (n - 2), exchange q.1 q.2) =
          (2 : ℂ) • (Sa + Sb + E) := by
        have : (∑ q ∈ P n, exchange q.1 q.2) - (∑ q ∈ P (n - 2), exchange q.1 q.2) =
            ((∑ q ∈ P n, exchange q.1 q.2) - (∑ q ∈ P (n - 1), exchange q.1 q.2)) +
            ((∑ q ∈ P (n - 1), exchange q.1 q.2) - (∑ q ∈ P (n - 2), exchange q.1 q.2)) := by abel
        rw [this, hsum2, hsum1, smul_add, smul_add]; abel
      rw [← smul_sub, htot, smul_smul]; norm_num
    have hcoef : (n : ℂ) * (1 - (n : ℂ) / 4) -
        ((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4) - 1 = 2 - (n : ℂ) := by ring
    change ((n : ℂ) * (1 - (n : ℂ) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
        (1 / 2 : ℂ) • ∑ q ∈ P n, exchange q.1 q.2 -
        ((((n - 2 : ℕ) : ℂ) * (1 - ((n - 2 : ℕ) : ℂ) / 4)) • 1 +
          (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) - 1 =
      (2 - (n : ℂ)) • 1 + Sa + Sb + E
    rw [hcast2]
    calc
      ((n : ℂ) * (1 - (n : ℂ) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
          (1 / 2 : ℂ) • ∑ q ∈ P n, exchange q.1 q.2 -
          ((((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4)) • 1 +
            (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) - 1
          = (((n : ℂ) * (1 - (n : ℂ) / 4) -
              ((n : ℂ) - 2) * (1 - ((n : ℂ) - 2) / 4) - 1) • 1) +
            ((1 / 2 : ℂ) • ∑ q ∈ P n, exchange q.1 q.2 -
              (1 / 2 : ℂ) • ∑ q ∈ P (n - 2), exchange q.1 q.2) := by
            simp only [sub_smul, one_smul]; abel
      _ = (2 - (n : ℂ)) • 1 + Sa + Sb + E := by rw [hcoef, hsub_sum]; abel
  rw [hEAE, hA_eq, hrhs]
  have h2 : (1 - (n : ℂ) / 2) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
      (1 - (n : ℂ) / 2) • (1 : Matrix (Qubits n) (Qubits n) ℂ) =
      (2 - (n : ℂ)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    rw [← add_smul]; congr 1; ring
  calc
    E + ((1 - (n : ℂ) / 2) • 1 + Sa) + ((1 - (n : ℂ) / 2) • 1 + Sb)
        = ((1 - (n : ℂ) / 2) • 1 + (1 - (n : ℂ) / 2) • 1) + Sa + Sb + E := by abel
    _ = (2 - (n : ℂ)) • 1 + Sa + Sb + E := by rw [h2]

private lemma legalJ_of_isPath {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) (hp : IsPath p) :
    LegalJ n (p ⟨n - 1, by omega⟩) := by
  have hstep : ∀ k (hk : k < n), p ⟨k, hk⟩ ≤ k + 1 ∧ p ⟨k, hk⟩ % 2 = (k + 1) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hp.1 hk]
      exact ⟨le_refl 1, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hst := hp.2 ⟨k, by omega⟩ hk
      dsimp only at hst
      rcases hst with hup | hdn
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  obtain ⟨h1, h2⟩ := hstep (n - 1) (by omega)
  exact ⟨by omega, by omega⟩

private lemma casimir_apply_of_mem_pathSpace {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {ψ : EuclideanSpace ℂ (Qubits n)} (hψ : ψ ∈ pathSpace p m2) (k : Fin n) :
    Matrix.toEuclideanLin (partialCasimir n ((k : ℕ) + 1)) ψ =
      (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • ψ := by
  have hk : ψ ∈ casimirEigenspace n ((k : ℕ) + 1) (p k) :=
    (Submodule.mem_iInf _).mp hψ.1 k
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hk
  exact hk

private lemma prefixSpace_eq_sup {n : ℕ} (hn : 3 ≤ n) (j2 : ℕ) (m2 : ℤ) (hm : LegalM j2 m2)
    (p : Fin n → ℕ) (hp : IsPath p) (hp_end : p ⟨n - 1, by omega⟩ = j2) :
    let W := (⨅ (k : Fin n) (_ : (k : ℕ) < n - 2), casimirEigenspace n ((k : ℕ) + 1) (p k)) ⊓
      spinSector n j2 ⊓ szEigenspace n m2
    W = ⨆ (r : Fin n → ℕ) (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
      ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k), pathSpace r m2 := by
  intro W
  have hJ : LegalJ n j2 := hp_end ▸ legalJ_of_isPath (by omega) p hp
  have hpb := CollectiveDFS.path_basis n (by omega)
  have hspan : (⨆ (r : Fin n → ℕ) (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2), pathSpace r m2) =
      dfs n j2 m2 := hpb.2.2 j2 hJ m2 hm
  apply le_antisymm
  · let U : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
      ⨆ (r : Fin n → ℕ) (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
        ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k), pathSpace r m2
    let V : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
      ⨆ (r : Fin n → ℕ) (_ : (IsPath r ∧ r ⟨n - 1, by omega⟩ = j2) ∧
        ¬ ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k), pathSpace r m2
    have hUV : dfs n j2 m2 ≤ U ⊔ V := by
      rw [← hspan]
      refine iSup₂_le fun r hr => ?_
      by_cases hpre : ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k
      · exact le_trans (le_iSup₂ (f := fun r (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
          ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) => pathSpace r m2) r ⟨hr.1, hr.2, hpre⟩)
          le_sup_left
      · exact le_trans (le_iSup₂ (f := fun r (_ : (IsPath r ∧ r ⟨n - 1, by omega⟩ = j2) ∧
          ¬ ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) => pathSpace r m2) r ⟨hr, hpre⟩)
          le_sup_right
    have hV_le_W_orth : V ≤ Wᗮ := by
      refine iSup₂_le fun r hr => ?_
      have hnot := hr.2
      push_neg at hnot
      rcases hnot with ⟨k, hk, hne⟩
      have hW_le : W ≤ casimirEigenspace n ((k : ℕ) + 1) (p k) :=
        le_trans inf_le_left (le_trans inf_le_left (iInf₂_le k hk))
      have hr_le : pathSpace r m2 ≤ casimirEigenspace n ((k : ℕ) + 1) (r k) :=
        le_trans inf_le_left (iInf_le _ k)
      have horth := (casimirEigenspace_ortho n ((k : ℕ) + 1) (p k) (r k) hne.symm).symm
      rw [Submodule.isOrtho_iff_le] at horth
      exact le_trans hr_le (le_trans horth (Submodule.orthogonal_le hW_le))
    have hV_le_U_orth : V ≤ Uᗮ := by
      refine iSup₂_le fun r hr => ?_
      rw [Submodule.le_orthogonal_iff_le_orthogonal]
      refine iSup₂_le fun r' hr' => ?_
      have hne : r' ≠ r := by
        intro heq; subst heq; exact hr.2 hr'.2.2
      have horth := hpb.2.1 r' r hr'.1 hr.1.1 hne m2
      exact Submodule.isOrtho_iff_le.mp horth
    intro ψ hψ
    have hψ_dfs : ψ ∈ dfs n j2 m2 := ⟨hψ.1.2, hψ.2⟩
    rcases Submodule.mem_sup.mp (hUV hψ_dfs) with ⟨u, hu, v, hv, rfl⟩
    have hv_orth : v ∈ Vᗮ := by
      have : v = (u + v) - u := by abel
      rw [this]
      refine Vᗮ.sub_mem ?_ ?_
      · exact (Submodule.le_orthogonal_iff_le_orthogonal.mp hV_le_W_orth) hψ
      · exact (Submodule.le_orthogonal_iff_le_orthogonal.mp hV_le_U_orth) hu
    have hv0 : v = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal V v).mp hv_orth v hv)
    simpa [hv0] using hu
  · refine iSup₂_le fun r hr => ?_
    refine le_inf (le_inf ?_ ?_) inf_le_right
    · refine le_iInf₂ fun k hk => ?_
      rw [← hr.2.2 k hk]
      exact le_trans inf_le_left (iInf_le _ k)
    · have h1 : pathSpace r m2 ≤ casimirEigenspace n n (r ⟨n - 1, by omega⟩) := by
        intro ψ hψ
        have hidx : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by dsimp; omega
        have hk := (Submodule.mem_iInf _).mp hψ.1 ⟨n - 1, by omega⟩
        simpa [hidx] using hk
      simpa [spinSector, hr.2.1] using h1

private lemma exchange_maps_prefixSpace {n : ℕ} (hn : 3 ≤ n) (j2 : ℕ) (m2 : ℤ) (p : Fin n → ℕ) :
    let E := exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
    let W := (⨅ (k : Fin n) (_ : (k : ℕ) < n - 2), casimirEigenspace n ((k : ℕ) + 1) (p k)) ⊓
      spinSector n j2 ⊓ szEigenspace n m2
    ∀ ψ ∈ W, Matrix.toEuclideanLin E ψ ∈ W := by
  intro E W ψ hψ
  have hab : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcomm := CollectiveDFS.exchange_commute_collective n
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show Matrix.toEuclideanLin E ψ ∈
        ⨅ (k : Fin n) (_ : (k : ℕ) < n - 2), casimirEigenspace n ((k : ℕ) + 1) (p k)
    rw [Submodule.mem_iInf]
    intro k
    rw [Submodule.mem_iInf]
    intro hk
    have hψk : ψ ∈ casimirEigenspace n ((k : ℕ) + 1) (p k) :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hψ.1.1 k) hk
    exact maps_casimirEigenspace_of_commute E
      (commute_exchange_last_two_casimir n ((k : ℕ) + 1) hn (by omega) (by omega)) ψ hψk
  · exact maps_casimirEigenspace_of_commute E (hcomm.2.1 _ _ hab) ψ hψ.1.2
  · exact hcomm.2.2.1 _ _ hab m2 ψ hψ.2

private lemma single_path_action {n : ℕ} (hn : 3 ≤ n) (j2 : ℕ) (m2 : ℤ) (hm : LegalM j2 m2)
    (p : Fin n → ℕ) (hp : IsPath p) (hp_end : p ⟨n - 1, by omega⟩ = j2)
    (huniq : ∀ r : Fin n → ℕ, IsPath r → r ⟨n - 1, by omega⟩ = j2 →
      (∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) → r = p)
    (c : ℂ)
    (hval : ((((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
        ((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1) - 1) -
      2 * (((p ⟨n - 2, by omega⟩ : ℂ) / 2) * ((p ⟨n - 2, by omega⟩ : ℂ) / 2 + 1) -
        ((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1) - 3 / 4)) = c) :
    ∀ ψ ∈ pathSpace p m2,
      Matrix.toEuclideanLin (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ = c • ψ := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let E := exchange a b
  let A := partialCasimir n (n - 1) - partialCasimir n (n - 2) -
    (3 / 4 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ)
  let W := (⨅ (k : Fin n) (_ : (k : ℕ) < n - 2), casimirEigenspace n ((k : ℕ) + 1) (p k)) ⊓
    spinSector n j2 ⊓ szEigenspace n m2
  have hW_eq : W = pathSpace p m2 := by
    dsimp only [W]
    rw [prefixSpace_eq_sup hn j2 m2 hm p hp hp_end]
    apply le_antisymm
    · refine iSup₂_le fun r hr => ?_
      rw [huniq r hr.1 hr.2.1 hr.2.2]
    · exact le_iSup₂ (f := fun r (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
        ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) => pathSpace r m2) p ⟨hp, hp_end, fun _ _ => rfl⟩
  let α : ℂ := ((p ⟨n - 2, by omega⟩ : ℂ) / 2) * ((p ⟨n - 2, by omega⟩ : ℂ) / 2 + 1) -
    ((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1) - 3 / 4
  let β : ℂ := ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
    ((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1) - 1
  have hA_act : ∀ φ ∈ pathSpace p m2, Matrix.toEuclideanLin A φ = α • φ := by
    intro φ hφ
    have h1 : Matrix.toEuclideanLin (partialCasimir n (n - 1)) φ =
        (((p ⟨n - 2, by omega⟩ : ℂ) / 2) * ((p ⟨n - 2, by omega⟩ : ℂ) / 2 + 1)) • φ := by
      have hidx : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) + 1 = n - 1 := by dsimp; omega
      simpa [hidx] using casimir_apply_of_mem_pathSpace hφ ⟨n - 2, by omega⟩
    have h2 : Matrix.toEuclideanLin (partialCasimir n (n - 2)) φ =
        (((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1)) • φ := by
      have hidx : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 = n - 2 := by dsimp; omega
      simpa [hidx] using casimir_apply_of_mem_pathSpace hφ ⟨n - 3, by omega⟩
    simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, h1, h2, α, sub_smul]
  have hR_act : ∀ φ ∈ pathSpace p m2,
      Matrix.toEuclideanLin (partialCasimir n n - partialCasimir n (n - 2) - 1) φ = β • φ := by
    intro φ hφ
    have h1 : Matrix.toEuclideanLin (partialCasimir n n) φ =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • φ := by
      have hidx : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by dsimp; omega
      simpa [hidx, hp_end] using casimir_apply_of_mem_pathSpace hφ ⟨n - 1, by omega⟩
    have h2 : Matrix.toEuclideanLin (partialCasimir n (n - 2)) φ =
        (((p ⟨n - 3, by omega⟩ : ℂ) / 2) * ((p ⟨n - 3, by omega⟩ : ℂ) / 2 + 1)) • φ := by
      have hidx : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 = n - 2 := by dsimp; omega
      simpa [hidx] using casimir_apply_of_mem_pathSpace hφ ⟨n - 3, by omega⟩
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, h1, h2, β, sub_smul, one_smul]
  intro ψ hψ
  have hEψ : Matrix.toEuclideanLin E ψ ∈ pathSpace p m2 := by
    rw [← hW_eq] at hψ ⊢
    exact exchange_maps_prefixSpace hn j2 m2 p ψ hψ
  have hmaster := congrArg (fun M => Matrix.toEuclideanLin M ψ) (master_identity n hn)
  simp only [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply] at hmaster
  change Matrix.toEuclideanLin E ψ + Matrix.toEuclideanLin A ψ +
      Matrix.toEuclideanLin E (Matrix.toEuclideanLin A (Matrix.toEuclideanLin E ψ)) =
    Matrix.toEuclideanLin (partialCasimir n n - partialCasimir n (n - 2) - 1) ψ at hmaster
  rw [hA_act ψ hψ, hA_act _ hEψ, map_smul, ← toEuclideanLin_mul_apply, exchange_mul_self,
    toEuclideanLin_one_apply, hR_act ψ hψ] at hmaster
  have heq : Matrix.toEuclideanLin E ψ = (β - 2 * α) • ψ := by
    have hsub : Matrix.toEuclideanLin E ψ + (2 * α) • ψ = β • ψ := by
      calc Matrix.toEuclideanLin E ψ + (2 * α) • ψ
          = Matrix.toEuclideanLin E ψ + α • ψ + α • ψ := by module
        _ = β • ψ := hmaster
    rw [sub_smul]
    exact eq_sub_of_add_eq hsub
  rw [heq, hval]

end ExchangeLastTwoAux

theorem solution (n : ℕ) (hn : 3 ≤ n) (j2 : ℕ) (m2 : ℤ) (hm : LegalM j2 m2) :
    (∀ p : Fin n → ℕ, IsPath p → p ⟨n - 3, by omega⟩ = j2 + 2 → p ⟨n - 2, by omega⟩ = j2 + 1 →
      p ⟨n - 1, by omega⟩ = j2 → ∀ ψ ∈ pathSpace p m2,
        Matrix.toEuclideanLin (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ = ψ) ∧
    (∀ p : Fin n → ℕ, IsPath p → p ⟨n - 3, by omega⟩ + 2 = j2 → p ⟨n - 2, by omega⟩ + 1 = j2 →
      p ⟨n - 1, by omega⟩ = j2 → ∀ ψ ∈ pathSpace p m2,
        Matrix.toEuclideanLin (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ = ψ) ∧
    (j2 = 0 → ∀ p : Fin n → ℕ, IsPath p → p ⟨n - 3, by omega⟩ = 0 → p ⟨n - 2, by omega⟩ = 1 →
      p ⟨n - 1, by omega⟩ = 0 → ∀ ψ ∈ pathSpace p m2,
        Matrix.toEuclideanLin (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ = -ψ) ∧
    (1 ≤ j2 → ∀ p q : Fin n → ℕ, IsPath p → IsPath q →
      (∀ k : Fin n, (k : ℕ) < n - 2 → p k = q k) →
      p ⟨n - 3, by omega⟩ = j2 → p ⟨n - 2, by omega⟩ = j2 + 1 → p ⟨n - 1, by omega⟩ = j2 →
      q ⟨n - 2, by omega⟩ + 1 = j2 → q ⟨n - 1, by omega⟩ = j2 →
      (∀ ψ ∈ pathSpace p m2 ⊔ pathSpace q m2,
        Matrix.toEuclideanLin (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ ∈
          pathSpace p m2 ⊔ pathSpace q m2) ∧
      ∀ ψ ∈ pathSpace p m2, ∀ φ ∈ pathSpace q m2, ‖ψ‖ = 1 → ‖φ‖ = 1 →
        inner ℂ ψ (Matrix.toEuclideanLin
            (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ) =
          ((-Real.cos (Real.arctan (2 * Real.sqrt ((j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1))))
            : ℝ) : ℂ) ∧
        inner ℂ φ (Matrix.toEuclideanLin
            (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) φ) =
          ((Real.cos (Real.arctan (2 * Real.sqrt ((j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1)))) : ℝ) : ℂ) ∧
        ‖inner ℂ φ (Matrix.toEuclideanLin
            (exchange (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) ψ)‖ =
          Real.sin (Real.arctan (2 * Real.sqrt ((j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h3 h2 h1 ψ hψ
    have hact := ExchangeLastTwoAux.single_path_action hn j2 m2 hm p hp h1 ?_ 1 ?_ ψ hψ
    · simpa using hact
    · intro r hr hr1 hpre
      ext k
      have hklt := k.isLt
      by_cases hk : (k : ℕ) < n - 2
      · exact hpre k hk
      · by_cases hk2 : (k : ℕ) = n - 2
        · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
          rw [hk_eq]
          have hr3 : r ⟨n - 3, by omega⟩ = j2 + 2 :=
            (hpre ⟨n - 3, by omega⟩ (by dsimp; omega)).trans h3
          have hs1 := hr.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
          have hs2 := hr.2 ⟨n - 2, by omega⟩ (by dsimp; omega)
          have heq1 : (⟨(⟨n - 3, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨(⟨n - 2, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hs1; rw [heq2] at hs2
          omega
        · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk_eq, hr1, h1]
    · rw [h3, h2]; push_cast; ring
  · intro p hp h3 h2 h1 ψ hψ
    have hact := ExchangeLastTwoAux.single_path_action hn j2 m2 hm p hp h1 ?_ 1 ?_ ψ hψ
    · simpa using hact
    · intro r hr hr1 hpre
      ext k
      have hklt := k.isLt
      by_cases hk : (k : ℕ) < n - 2
      · exact hpre k hk
      · by_cases hk2 : (k : ℕ) = n - 2
        · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
          rw [hk_eq]
          have hr3 : r ⟨n - 3, by omega⟩ + 2 = j2 := by
            rw [hpre ⟨n - 3, by omega⟩ (by dsimp; omega)]; exact h3
          have hs1 := hr.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
          have hs2 := hr.2 ⟨n - 2, by omega⟩ (by dsimp; omega)
          have heq1 : (⟨(⟨n - 3, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨(⟨n - 2, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hs1; rw [heq2] at hs2
          omega
        · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk_eq, hr1, h1]
    · have h3c : (p ⟨n - 3, by omega⟩ : ℂ) = (j2 : ℂ) - 2 := by
        have : (p ⟨n - 3, by omega⟩ : ℂ) + 2 = (j2 : ℂ) := by exact_mod_cast h3
        linear_combination this
      have h2c : (p ⟨n - 2, by omega⟩ : ℂ) = (j2 : ℂ) - 1 := by
        have : (p ⟨n - 2, by omega⟩ : ℂ) + 1 = (j2 : ℂ) := by exact_mod_cast h2
        linear_combination this
      rw [h3c, h2c]; ring
  · rintro rfl p hp h3 h2 h1 ψ hψ
    have hact := ExchangeLastTwoAux.single_path_action hn 0 m2 hm p hp h1 ?_ (-1) ?_ ψ hψ
    · simpa using hact
    · intro r hr hr1 hpre
      ext k
      have hklt := k.isLt
      by_cases hk : (k : ℕ) < n - 2
      · exact hpre k hk
      · by_cases hk2 : (k : ℕ) = n - 2
        · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
          rw [hk_eq]
          have hr3 : r ⟨n - 3, by omega⟩ = 0 :=
            (hpre ⟨n - 3, by omega⟩ (by dsimp; omega)).trans h3
          have hs1 := hr.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
          have heq1 : (⟨(⟨n - 3, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hs1
          omega
        · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk_eq, hr1, h1]
    · rw [h3, h2]; norm_num
  · intro hj2 p q hp hq hpre hp3 hp2 hp1 hq2 hq1
    let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let E := exchange a b
    let A := partialCasimir n (n - 1) - partialCasimir n (n - 2) -
      (3 / 4 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ)
    let W := (⨅ (k : Fin n) (_ : (k : ℕ) < n - 2), casimirEigenspace n ((k : ℕ) + 1) (p k)) ⊓
      spinSector n j2 ⊓ szEigenspace n m2
    have hW_eq : W = pathSpace p m2 ⊔ pathSpace q m2 := by
      dsimp only [W]
      rw [ExchangeLastTwoAux.prefixSpace_eq_sup hn j2 m2 hm p hp hp1]
      apply le_antisymm
      · refine iSup₂_le fun r hr => ?_
        have hr_cases : r = p ∨ r = q := by
          have hr3 : r ⟨n - 3, by omega⟩ = j2 :=
            (hr.2.2 ⟨n - 3, by omega⟩ (by dsimp; omega)).trans hp3
          have hs1 := hr.1.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
          have heq1 : (⟨(⟨n - 3, by omega⟩ : Fin n) + 1, by dsimp; omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hs1
          rcases hs1 with hup | hdn
          · left
            ext k
            have hklt := k.isLt
            by_cases hk : (k : ℕ) < n - 2
            · exact hr.2.2 k hk
            · by_cases hk2 : (k : ℕ) = n - 2
              · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
                rw [hk_eq]; omega
              · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hk_eq, hr.2.1, hp1]
          · right
            ext k
            have hklt := k.isLt
            by_cases hk : (k : ℕ) < n - 2
            · exact (hr.2.2 k hk).trans (hpre k hk)
            · by_cases hk2 : (k : ℕ) = n - 2
              · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
                rw [hk_eq]; omega
              · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hk_eq, hr.2.1, hq1]
        rcases hr_cases with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
      · refine sup_le ?_ ?_
        · exact le_iSup₂ (f := fun r (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
            ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) => pathSpace r m2) p ⟨hp, hp1, fun _ _ => rfl⟩
        · exact le_iSup₂ (f := fun r (_ : IsPath r ∧ r ⟨n - 1, by omega⟩ = j2 ∧
            ∀ k : Fin n, (k : ℕ) < n - 2 → r k = p k) => pathSpace r m2) q
            ⟨hq, hq1, fun k hk => (hpre k hk).symm⟩
    have hE_maps : ∀ ψ ∈ pathSpace p m2 ⊔ pathSpace q m2,
        Matrix.toEuclideanLin E ψ ∈ pathSpace p m2 ⊔ pathSpace q m2 := by
      rw [← hW_eq]; exact ExchangeLastTwoAux.exchange_maps_prefixSpace hn j2 m2 p
    refine ⟨hE_maps, ?_⟩
    intro ψ hψ φ hφ hψn hφn
    have hpq_ne : p ≠ q := by
      intro h; have := congrFun h ⟨n - 2, by omega⟩; omega
    have hpb := CollectiveDFS.path_basis n (by omega)
    have hdim_p : Module.finrank ℂ (pathSpace p m2) = 1 := hpb.1 p hp m2 (hp1 ▸ hm)
    have hdim_q : Module.finrank ℂ (pathSpace q m2) = 1 := hpb.1 q hq m2 (hq1 ▸ hm)
    have horth_pq : inner ℂ ψ φ = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp (hpb.2.1 p q hp hq hpq_ne m2)) ψ hψ φ hφ
    have horth_qp : inner ℂ φ ψ = 0 := by rw [← inner_conj_symm, horth_pq, map_zero]
    have hspan_p : Submodule.span ℂ {ψ} = pathSpace p m2 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hψ
      · rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hψn; norm_num at hψn), hdim_p]
    have hspan_q : Submodule.span ℂ {φ} = pathSpace q m2 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hφ
      · rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hφn; norm_num at hφn), hdim_q]
    have hdecomp : ∀ v ∈ pathSpace p m2 ⊔ pathSpace q m2,
        v = inner ℂ ψ v • ψ + inner ℂ φ v • φ := by
      intro v hv
      rcases Submodule.mem_sup.mp hv with ⟨vp, hvp, vq, hvq, rfl⟩
      rw [← hspan_p, Submodule.mem_span_singleton] at hvp
      rw [← hspan_q, Submodule.mem_span_singleton] at hvq
      rcases hvp with ⟨cp, rfl⟩
      rcases hvq with ⟨cq, rfl⟩
      simp [hψn, hφn, horth_pq, horth_qp]
    let cA : ℂ := inner ℂ ψ (Matrix.toEuclideanLin E ψ)
    let cD : ℂ := inner ℂ φ (Matrix.toEuclideanLin E φ)
    let cB : ℂ := inner ℂ φ (Matrix.toEuclideanLin E ψ)
    have hEψ_eq : Matrix.toEuclideanLin E ψ = cA • ψ + cB • φ :=
      hdecomp _ (hE_maps ψ (Submodule.mem_sup_left hψ))
    have hEφ_inner : inner ℂ ψ (Matrix.toEuclideanLin E φ) = starRingEnd ℂ cB := by
      rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        (ExchangeLastTwoAux.exchange_isHermitian a b).eq]
    have hEφ_eq : Matrix.toEuclideanLin E φ = starRingEnd ℂ cB • ψ + cD • φ := by
      rw [← hEφ_inner]; exact hdecomp _ (hE_maps φ (Submodule.mem_sup_right hφ))
    have hE2ψ : Matrix.toEuclideanLin E (Matrix.toEuclideanLin E ψ) = ψ := by
      rw [← ExchangeLastTwoAux.toEuclideanLin_mul_apply, ExchangeLastTwoAux.exchange_mul_self,
        ExchangeLastTwoAux.toEuclideanLin_one_apply]
    have hE2ψ_exp : (cA * cA + cB * starRingEnd ℂ cB) • ψ + (cA * cB + cB * cD) • φ = ψ := by
      have h := hE2ψ
      rw [hEψ_eq, map_add, map_smul, map_smul, hEψ_eq, hEφ_eq] at h
      calc (cA * cA + cB * starRingEnd ℂ cB) • ψ + (cA * cB + cB * cD) • φ
          = cA • (cA • ψ + cB • φ) + cB • (starRingEnd ℂ cB • ψ + cD • φ) := by module
        _ = ψ := h
    have hnorm_sq : cA * cA + cB * starRingEnd ℂ cB = 1 := by
      have := congrArg (fun v => inner ℂ ψ v) hE2ψ_exp
      simpa [hψn, horth_pq] using this
    have hoff_sq : cB * (cA + cD) = 0 := by
      have := congrArg (fun v => inner ℂ φ v) hE2ψ_exp
      have h0 : cA * cB + cB * cD = 0 := by
        simpa [hφn, horth_qp] using this
      linear_combination h0
    have hAψ : Matrix.toEuclideanLin A ψ = ((j2 : ℂ) / 2) • ψ := by
      have h1 : Matrix.toEuclideanLin (partialCasimir n (n - 1)) ψ =
          ((((j2 + 1 : ℕ) : ℂ) / 2) * (((j2 + 1 : ℕ) : ℂ) / 2 + 1)) • ψ := by
        have hidx : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) + 1 = n - 1 := by dsimp; omega
        simpa [hidx, hp2] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hψ ⟨n - 2, by omega⟩
      have h2 : Matrix.toEuclideanLin (partialCasimir n (n - 2)) ψ =
          (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • ψ := by
        have hidx : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 = n - 2 := by dsimp; omega
        simpa [hidx, hp3] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hψ ⟨n - 3, by omega⟩
      simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        ExchangeLastTwoAux.toEuclideanLin_one_apply, h1, h2, ← sub_smul]
      congr 1; push_cast; ring
    have hAφ : Matrix.toEuclideanLin A φ = (-((j2 : ℂ) / 2 + 1)) • φ := by
      have hq3 : q ⟨n - 3, by omega⟩ = j2 :=
        (hpre ⟨n - 3, by omega⟩ (by dsimp; omega)).symm.trans hp3
      have hq2c : (q ⟨n - 2, by omega⟩ : ℂ) = (j2 : ℂ) - 1 := by
        have : (q ⟨n - 2, by omega⟩ : ℂ) + 1 = (j2 : ℂ) := by exact_mod_cast hq2
        linear_combination this
      have h1 : Matrix.toEuclideanLin (partialCasimir n (n - 1)) φ =
          (((q ⟨n - 2, by omega⟩ : ℂ) / 2) * ((q ⟨n - 2, by omega⟩ : ℂ) / 2 + 1)) • φ := by
        have hidx : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) + 1 = n - 1 := by dsimp; omega
        simpa [hidx] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hφ ⟨n - 2, by omega⟩
      have h2 : Matrix.toEuclideanLin (partialCasimir n (n - 2)) φ =
          (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • φ := by
        have hidx : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 = n - 2 := by dsimp; omega
        simpa [hidx, hq3] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hφ ⟨n - 3, by omega⟩
      simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        ExchangeLastTwoAux.toEuclideanLin_one_apply, h1, h2, hq2c, ← sub_smul]
      congr 1; ring
    have hRψ : Matrix.toEuclideanLin (partialCasimir n n - partialCasimir n (n - 2) - 1) ψ = -ψ := by
      have h1 : Matrix.toEuclideanLin (partialCasimir n n) ψ =
          (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • ψ := by
        have hidx : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by dsimp; omega
        simpa [hidx, hp1] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hψ ⟨n - 1, by omega⟩
      have h2 : Matrix.toEuclideanLin (partialCasimir n (n - 2)) ψ =
          (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • ψ := by
        have hidx : ((⟨n - 3, by omega⟩ : Fin n) : ℕ) + 1 = n - 2 := by dsimp; omega
        simpa [hidx, hp3] using ExchangeLastTwoAux.casimir_apply_of_mem_pathSpace hψ ⟨n - 3, by omega⟩
      simp [h1, h2]
    have hmaster := congrArg (fun M => Matrix.toEuclideanLin M ψ) (ExchangeLastTwoAux.master_identity n hn)
    simp only [map_add, LinearMap.add_apply, ExchangeLastTwoAux.toEuclideanLin_mul_apply] at hmaster
    change Matrix.toEuclideanLin E ψ + Matrix.toEuclideanLin A ψ +
        Matrix.toEuclideanLin E (Matrix.toEuclideanLin A (Matrix.toEuclideanLin E ψ)) =
      Matrix.toEuclideanLin (partialCasimir n n - partialCasimir n (n - 2) - 1) ψ at hmaster
    have hEAEψ : Matrix.toEuclideanLin E (Matrix.toEuclideanLin A (Matrix.toEuclideanLin E ψ)) =
        (((j2 : ℂ) / 2) * cA * cA - ((j2 : ℂ) / 2 + 1) * cB * starRingEnd ℂ cB) • ψ +
        (((j2 : ℂ) / 2) * cA * cB - ((j2 : ℂ) / 2 + 1) * cB * cD) • φ := by
      rw [hEψ_eq, map_add, map_smul, map_smul, hAψ, hAφ, map_add, map_smul, map_smul,
        map_smul, map_smul, hEψ_eq, hEφ_eq]
      module
    rw [hEAEψ, hEψ_eq, hAψ, hRψ] at hmaster
    have hdiag_eq : cA + (j2 : ℂ) / 2 +
        (((j2 : ℂ) / 2) * cA * cA - ((j2 : ℂ) / 2 + 1) * cB * starRingEnd ℂ cB) = -1 := by
      have := congrArg (fun v => inner ℂ ψ v) hmaster
      simpa [hψn, horth_pq] using this
    have hoff_eq : cB * (1 + ((j2 : ℂ) / 2) * cA - ((j2 : ℂ) / 2 + 1) * cD) = 0 := by
      have := congrArg (fun v => inner ℂ φ v) hmaster
      have h0 : cB + (((j2 : ℂ) / 2) * cA * cB - ((j2 : ℂ) / 2 + 1) * cB * cD) = 0 := by
        simpa [hφn, horth_qp] using this
      linear_combination h0
    have hcB_ne : cB ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hnorm_sq
      rw [h0, mul_zero, zero_mul, sub_zero] at hdiag_eq
      have hquad : cA * (((j2 : ℂ) + 1) * cA + 1) = 0 := by
        linear_combination hdiag_eq + ((j2 : ℂ) / 2 + 1) * hnorm_sq
      have h2 : cA = 1 ∨ cA = -1 := by
        have : (cA - 1) * (cA + 1) = 0 := by linear_combination hnorm_sq
        rcases mul_eq_zero.mp this with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact eq_neg_of_add_eq_zero_left h
      have hj2_ne0 : (j2 : ℂ) ≠ 0 := by exact_mod_cast (show j2 ≠ 0 by omega)
      have hj2_ne2 : (j2 : ℂ) + 2 ≠ 0 := by
        have : (0 : ℝ) < (j2 : ℝ) + 2 := by positivity
        exact_mod_cast ne_of_gt this
      rcases h2 with hc1 | hc1
      · rw [hc1] at hquad; simp at hquad; exact hj2_ne2 (by linear_combination hquad)
      · rw [hc1] at hquad; simp at hquad; omega
    have hcD_eq_neg : cD = -cA := by
      have := (mul_eq_zero.mp hoff_sq).resolve_left hcB_ne
      exact eq_neg_of_add_eq_zero_right this
    have hcA_val : cA = -((1 : ℂ) / ((j2 : ℂ) + 1)) := by
      have hlin := (mul_eq_zero.mp hoff_eq).resolve_left hcB_ne
      rw [hcD_eq_neg] at hlin
      have hden : (j2 : ℂ) + 1 ≠ 0 := by
        have : (0 : ℝ) < (j2 : ℝ) + 1 := by positivity
        exact_mod_cast ne_of_gt this
      have hmul : ((j2 : ℂ) + 1) * cA = -1 := by linear_combination hlin
      rw [eq_neg_iff_add_eq_zero]
      field_simp [hden]
      linear_combination hmul
    have hcD_val : cD = (1 : ℂ) / ((j2 : ℂ) + 1) := by
      rw [hcD_eq_neg, hcA_val, neg_neg]
    let x : ℝ := 2 * Real.sqrt ((j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1))
    have hj_nonneg : 0 ≤ (j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1) := by positivity
    have hsqrt_denom : Real.sqrt (1 + x ^ 2) = (j2 : ℝ) + 1 := by
      have h1 : 1 + x ^ 2 = ((j2 : ℝ) + 1) ^ 2 := by
        dsimp [x]
        rw [mul_pow, Real.sq_sqrt hj_nonneg]
        ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hcos_eq : Real.cos (Real.arctan x) = 1 / ((j2 : ℝ) + 1) := by
      rw [Real.cos_arctan, hsqrt_denom]
    have hsin_eq : Real.sin (Real.arctan x) = x / ((j2 : ℝ) + 1) := by
      rw [Real.sin_arctan, hsqrt_denom]
    refine ⟨?_, ?_, ?_⟩
    · change cA = ((-Real.cos (Real.arctan x) : ℝ) : ℂ)
      rw [hcA_val, hcos_eq]
      push_cast; ring
    · change cD = ((Real.cos (Real.arctan x) : ℝ) : ℂ)
      rw [hcD_val, hcos_eq]
      push_cast; ring
    · change ‖cB‖ = Real.sin (Real.arctan x)
      rw [hsin_eq]
      have hmod_sq : ‖cB‖ ^ 2 = (x / ((j2 : ℝ) + 1)) ^ 2 := by
        have hre := congrArg Complex.re hnorm_sq
        have hB_re : (cB * starRingEnd ℂ cB).re = ‖cB‖ ^ 2 := by
          rw [mul_comm, Complex.conj_mul']
          have : ((‖cB‖ : ℂ) ^ 2) = (((‖cB‖ ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        have hA_re : (cA * cA).re = (1 / ((j2 : ℝ) + 1)) ^ 2 := by
          rw [hcA_val]
          have : (-((1 : ℂ) / ((j2 : ℂ) + 1))) * (-((1 : ℂ) / ((j2 : ℂ) + 1))) =
              (((1 / ((j2 : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [Complex.add_re, hA_re, hB_re, Complex.one_re] at hre
        have hx2 : x ^ 2 = 4 * ((j2 : ℝ) / 2 * ((j2 : ℝ) / 2 + 1)) := by
          dsimp [x]; rw [mul_pow, Real.sq_sqrt hj_nonneg]; ring
        have hden : ((j2 : ℝ) + 1) ≠ 0 := by positivity
        have h1 : ‖cB‖ ^ 2 = 1 - (1 / ((j2 : ℝ) + 1)) ^ 2 := by linarith
        rw [h1, div_pow, div_pow, hx2]
        field_simp [hden]
        ring
      have hpos_rhs : 0 ≤ x / ((j2 : ℝ) + 1) := by positivity
      rw [← Real.sqrt_sq (norm_nonneg cB), ← Real.sqrt_sq hpos_rhs, hmod_sq]
