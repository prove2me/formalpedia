-- Prove2me | solution 1 for SFHeisGap.theorem_1_tight
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:51:01.269722+00:00
-- url     : https://prove2.me/submissions/15fd5b11-3129-488f-88e1-04ca46472521

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

open SFHeisGap

/-- `Z` on qubit `i` is diagonal with entries `±1`. -/
private lemma onQubit_Z_diag {n : ℕ} (i : Fin n) :
    onQubit i pauliZ = Matrix.diagonal (fun x : Fin n → Fin 2 => if x i = 0 then (1 : ℂ) else -1) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    generalize x i = a
    fin_cases a <;> simp [pauliZ]
  · rw [if_neg hxy]
    split_ifs with h
    · have hi : x i ≠ y i := by
        intro h'
        apply hxy
        funext k
        by_cases hk : k = i
        · subst hk; exact h'
        · exact h k hk
      revert hi
      generalize x i = a
      generalize y i = b
      intro hab
      fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
    · rfl

/-- The energies of the pure field Hamiltonian. -/
private noncomputable def energy {n : ℕ} (μ : ℝ) (x : Fin n → Fin 2) : ℝ :=
  -(μ * ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else -1))

private lemma ham_diag {n : ℕ} (μ : ℝ) :
    -((μ : ℂ) • sumZ n) = Matrix.diagonal (fun x : Fin n → Fin 2 => ((energy μ x : ℝ) : ℂ)) := by
  ext x y
  simp only [sumZ, onQubit_Z_diag, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.diagonal_apply, energy, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    push_cast
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · simp [hxy]

private lemma sum_pm_le {n : ℕ} (x : Fin n → Fin 2) :
    ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else -1) ≤ n := by
  calc ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else -1) ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
    _ = n := by simp

private lemma sum_pm_le_of_ne {n : ℕ} (x : Fin n → Fin 2) (i₀ : Fin n) (h : x i₀ ≠ 0) :
    ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else -1) ≤ n - 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_neg h]
  have h1 : ∑ i ∈ Finset.univ.erase i₀, (if x i = 0 then (1 : ℝ) else -1) ≤
      ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> norm_num
  have h2 : ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) = n - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
      intro hn; subst hn; exact i₀.elim0)
    rw [Nat.cast_sub this]
    simp
  linarith

theorem solution {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (hμ : 0 ≤ μ) :
    (∃ D : HeisData n, D.IsSF ∧ D.ham = -((μ : ℂ) • sumZ n) ∧ ∀ i, D.μz i = μ) ∧
      eigE (-((μ : ℂ) • sumZ n)) 2 - eigE (-((μ : ℂ) • sumZ n)) 1 = 2 * μ := by
  constructor
  · -- the data: no edges, no couplings, Z-field `µ` everywhere
    refine ⟨⟨⊥, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ => 0, fun _ => 0, fun _ => μ⟩, ⟨?_, fun _ => hμ⟩, ?_, fun _ => rfl⟩
    · intro p hp
      simp [HeisData.edges] at hp
    · have hE : (⟨⊥, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
          fun _ => 0, fun _ => 0, fun _ => μ⟩ : HeisData n).edges = ∅ := by
        simp [HeisData.edges]
      simp only [HeisData.ham, hE, Finset.sum_empty, neg_zero, zero_sub, Complex.ofReal_zero,
        zero_smul, zero_add, sumZ, Finset.smul_sum]
  · rw [ham_diag]
    -- the spectrum is the multiset of energies
    have hspec : eigAsc (Matrix.diagonal (fun x : Fin n → Fin 2 => ((energy μ x : ℝ) : ℂ))) =
        ((Finset.univ : Finset (Fin n → Fin 2)).val.map (energy μ)).sort (· ≤ ·) := by
      unfold eigAsc
      rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
      have hm : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((energy μ i : ℝ) : ℂ))
          (Finset.univ : Finset (Fin n → Fin 2)).val) =
          ((Finset.univ : Finset (Fin n → Fin 2)).val.map (fun i => ((energy μ i : ℝ) : ℂ))).map
            (fun a => Polynomial.X - Polynomial.C a) := by
        rw [Multiset.map_map]; rfl
      rw [hm, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
      congr 1
    -- the ground state `0` and a first excited state `x₁`
    set x₁ : Fin n → Fin 2 := fun i => if i.val = 0 then 1 else 0 with hx₁
    have hx₁0 : x₁ ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [hx₁] at this
    have hE0 : energy μ (0 : Fin n → Fin 2) = -(μ * n) := by
      simp [energy]
    have hE1 : energy μ x₁ = -(μ * (n - 2)) := by
      unfold energy
      congr 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      have h0 : x₁ ⟨0, hn⟩ ≠ 0 := by simp [hx₁]
      rw [if_neg h0]
      have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          (if x₁ i = 0 then (1 : ℝ) else -1) = 1 := by
        intro i hi
        have hi' : i.val ≠ 0 := by
          intro h; apply Finset.ne_of_mem_erase hi; exact Fin.ext h
        simp [hx₁, hi']
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub hn]
      push_cast
      ring
    have hge0 : ∀ x : Fin n → Fin 2, energy μ (0 : Fin n → Fin 2) ≤ energy μ x := by
      intro x
      rw [hE0]
      unfold energy
      have := sum_pm_le x
      nlinarith
    have hge1 : ∀ x : Fin n → Fin 2, x ≠ 0 → energy μ x₁ ≤ energy μ x := by
      intro x hx
      rw [hE1]
      unfold energy
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
        by_contra h
        push_neg at h
        exact hx (funext h)
      have := sum_pm_le_of_ne x i₀ hi₀
      nlinarith
    -- peel off the two smallest energies
    have hu : (Finset.univ : Finset (Fin n → Fin 2)).val =
        0 ::ₘ (x₁ ::ₘ ((Finset.univ.erase 0).erase x₁).val) := by
      have h1 : x₁ ∈ (Finset.univ : Finset (Fin n → Fin 2)).erase 0 :=
        Finset.mem_erase.mpr ⟨hx₁0, Finset.mem_univ _⟩
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr h1), Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ_val _)]
    have hsort : ((Finset.univ : Finset (Fin n → Fin 2)).val.map (energy μ)).sort (· ≤ ·) =
        energy μ (0 : Fin n → Fin 2) :: energy μ x₁ ::
          ((((Finset.univ.erase 0).erase x₁).val.map (energy μ)).sort (· ≤ ·)) := by
      rw [hu, Multiset.map_cons, Multiset.map_cons, Multiset.sort_cons, Multiset.sort_cons]
      · intro b hb
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hb
        have hy' : y ∈ (Finset.univ.erase 0).erase x₁ := hy
        exact hge1 y (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy'))
      · intro b hb
        rcases Multiset.mem_cons.mp hb with h | h
        · rw [h]; exact hge0 x₁
        · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
          exact hge0 y
    simp only [eigE, hspec, hsort]
    simp only [Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, Nat.sub_self]
    rw [hE0, hE1]
    ring
