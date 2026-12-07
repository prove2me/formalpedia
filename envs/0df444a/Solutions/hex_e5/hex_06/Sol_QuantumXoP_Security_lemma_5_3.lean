-- Prove2me | solution 1 for QuantumXoP.Security.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:59:29.614828+00:00
-- url     : https://prove2.me/submissions/6da5fc24-5efd-4fc0-9f5f-1bca97cac1ba

import Mathlib
import Definitions.hex_44.hex_34.Def_QuantumXoP_Security_Fourier

open QAlgorithms QuantumXoP.Security
open scoped ComplexConjugate

lemma qxop53_conj_chi {n : ℕ} (γ f : Fn n) : conj (chi γ f) = chi γ f := by
  unfold chi
  rw [map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold chiStr; split_ifs <;> simp

lemma qxop53_permLaw {n : ℕ} (f : Fn n) :
    permLaw n f = PMF.map (fun p : Equiv.Perm (Qubits n) => (p : Qubits n → Qubits n))
      (PMF.uniformOfFintype _) f := by
  unfold permLaw
  show PMF.map id (PMF.bind _ (fun a => PMF.pure _)) f = _
  rw [PMF.map_id]
  rfl

lemma qxop53_coeff {n : ℕ} (γ : Fn n) :
    QuantumXoP.Security.fourierCoeff (density (permLaw n)) γ =
      ((Fintype.card (Equiv.Perm (Qubits n)) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Qubits n), chi γ σ := by
  have hF : ((Fintype.card (Fn n) : ℂ)) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ f : Fn n, conj (chi γ f) * density (permLaw n) f =
      (Fintype.card (Fn n) : ℂ) * ∑ σ : Equiv.Perm (Qubits n),
        if f = (σ : Qubits n → Qubits n) then
          chi γ σ * ((Fintype.card (Equiv.Perm (Qubits n)) : ℂ))⁻¹ else 0 := by
    intro f
    rw [density, qxop53_permLaw, qxop53_conj_chi, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (by
      intro a _; split_ifs <;> simp)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · subst h
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      ring
    · simp
  unfold QuantumXoP.Security.fourierCoeff innerF
  rw [Finset.sum_congr rfl fun f _ => key f]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hF, one_mul, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma qxop53_chi_restrict {n d : ℕ} (γ : Fn n) (e : Fin d ≃ supp γ) (f : Fn n) :
    chi γ f = ∏ i : Fin d, chiStr (γ (e i : Qubits n)) (f (e i)) := by
  unfold chi
  rw [← Finset.prod_subset (Finset.subset_univ (supp γ))]
  · rw [← Finset.prod_coe_sort]
    exact (Fintype.prod_equiv e _ _ (fun i => rfl)).symm
  · intro x _ hx
    have : γ x = 0 := by simpa [supp] using hx
    have h0 : dotBits (γ x) (f x) = false := by
      rw [this]; unfold dotBits
      exact Finset.sum_eq_zero fun k _ => by cases f x k <;> rfl
    simp [chiStr, h0]

theorem solution {n d : ℕ} (γ : Fn n) (_hγ : charDeg γ = d) (e : Fin d ≃ supp γ) :
    QuantumXoP.Security.fourierCoeff (density (permLaw n)) γ =
      ((Fintype.card (Fin d ↪ Qubits n) : ℂ))⁻¹ *
        ∑ z : Fin d ↪ Qubits n, ∏ i : Fin d, chiStr (γ (e i : Qubits n)) (z i) := by
  classical
  set g : (Fin d ↪ Qubits n) → ℂ := fun z => ∏ i : Fin d, chiStr (γ (e i : Qubits n)) (z i)
  let e' : Fin d ↪ Qubits n := ⟨fun i => (e i : Qubits n), fun i j h => e.injective (Subtype.ext h)⟩
  have hpt := Equiv.Perm.isMultiplyPretransitive (Qubits n) d
  let fib : (Fin d ↪ Qubits n) → Finset (Equiv.Perm (Qubits n)) :=
    fun z => Finset.univ.filter fun σ => σ • e' = z
  have hfib : ∀ z, (fib z).card = (fib e').card := by
    intro z
    obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Qubits n)) z e'
    refine Finset.card_nbij' (π * ·) (π⁻¹ * ·) ?_ ?_ ?_ ?_
    · intro σ hσ; simp only [fib, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [mul_smul, hσ, hπ]
    · intro σ hσ; simp only [fib, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [mul_smul, hσ, ← hπ, inv_smul_smul]
    · intro σ _; simp
    · intro σ _; simp
  have hsum : ∑ σ : Equiv.Perm (Qubits n), chi γ σ =
      ∑ z : Fin d ↪ Qubits n, ((fib z).card : ℂ) * g z := by
    have : ∀ σ : Equiv.Perm (Qubits n), chi γ σ = g (σ • e') := by
      intro σ; rw [qxop53_chi_restrict γ e]; rfl
    simp_rw [this]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ • e') (t := Finset.univ) (by simp)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g z) (by intro σ hσ; simp at hσ; rw [hσ])]
    simp [fib]
  have hcard : (Fintype.card (Equiv.Perm (Qubits n)) : ℂ) =
      (Fintype.card (Fin d ↪ Qubits n) : ℂ) * (fib e').card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Qubits n) => σ • e')
      (s := Finset.univ) (t := Finset.univ) (by simp)
    rw [Finset.card_univ] at this
    rw [this]; push_cast
    rw [Finset.sum_congr rfl (g := fun _ => ((fib e').card : ℂ)) (fun z _ => by
      have := hfib z; simp only [fib] at this ⊢; exact_mod_cast this)]
    simp [Finset.card_univ]
  have hP : (Fintype.card (Equiv.Perm (Qubits n)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [qxop53_coeff, hsum]
  simp_rw [hfib]
  rw [← Finset.mul_sum, hcard] at *
  have hE : (Fintype.card (Fin d ↪ Qubits n) : ℂ) ≠ 0 := fun h => hP (by rw [h, zero_mul])
  have hc : ((fib e').card : ℂ) ≠ 0 := fun h => hP (by rw [h, mul_zero])
  field_simp
