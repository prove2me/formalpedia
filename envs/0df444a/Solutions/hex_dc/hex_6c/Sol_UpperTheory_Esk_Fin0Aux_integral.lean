-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:24:26.428009+00:00
-- url     : https://prove2.me/submissions/b43ec53c-2557-4bc0-94c9-6df168c80548

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
import Theorems.hex_21.hex_85.Thm_UpperTheory_Esk_Fin0Aux_lam_apply
import Theorems.hex_6d.hex_21.Thm_UpperTheory_Esk_Fin0Aux_factors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution {J : Type} [DecidableEq J] (ν : Valuation ℂ ℝ≥0) (L : Finset J) (S : Finset (J → ℂ))
    (a : (J → ℂ) → ℂ)
    (hB : ∀ W : List J, (∀ j ∈ L, 1 ≤ W.count j) → ν (∑ s ∈ S, a s * (W.map s).prod) ≤ 1)
    (t : J → ℂ) (ht : t ∈ S) (hat : a t ≠ 0) (htL : ∀ j ∈ L, t j ≠ 0) (j0 : J) : ν (t j0) ≤ 1 := by
  classical
  have hj : ∀ u ∈ S.erase t, ∃ j, u j ≠ t j := by
    intro u hu
    by_contra h
    push_neg at h
    exact (Finset.ne_of_mem_erase hu) (funext h)
  have : Nonempty J := ⟨j0⟩
  choose! jj hjj using hj
  let c : ℂ → ℂ := fun x => if ν x ≤ 1 then 1 else x⁻¹
  have hc : ∀ x, ν (c x) ≤ 1 ∧ ν (c x * x) ≤ 1 ∧ c x ≠ 0 := by
    intro x
    by_cases hx : ν x ≤ 1
    · simp only [c, if_pos hx, one_mul]; exact ⟨by simp, hx, one_ne_zero⟩
    · simp only [c, if_neg hx]
      push_neg at hx
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      refine ⟨?_, ?_, inv_ne_zero hx0⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx.le
      · rw [inv_mul_cancel₀ hx0]; simp
  let Fs : List (ℂ × J × ℂ) :=
    (S.erase t).toList.map fun u => (c (u (jj u)), jj u, -(c (u (jj u)) * u (jj u)))
  have hFs : ∀ f ∈ Fs, ν f.1 ≤ 1 ∧ ν f.2.2 ≤ 1 := by
    intro f hf
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨(hc _).1, by rw [Valuation.map_neg]; exact (hc _).2.1⟩
  have hP : ∀ (W : List J) (j : J), (∀ i ∈ L, 1 ≤ W.count i) → (∀ i ∈ L, 1 ≤ (W ++ [j]).count i) := by
    intro W j hW i hi
    rw [List.count_append]
    have := hW i hi
    omega
  have key := factors ν (lam S a) (fun W => ∀ j ∈ L, 1 ≤ W.count j) hP 1
    (fun W hW => by rw [lam_apply]; exact hB W hW) Fs hFs
  have hR0 : ∀ u ∈ S, u ≠ t → (Fs.map fun f => f.1 * u f.2.1 + f.2.2).prod = 0 := by
    intro u hu hne
    apply List.prod_eq_zero
    refine List.mem_map.2 ⟨(c (u (jj u)), jj u, -(c (u (jj u)) * u (jj u))), ?_, ?_⟩
    · exact List.mem_map.2 ⟨u, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hne, hu⟩), rfl⟩
    · simp
  have hRt : (Fs.map fun f => f.1 * t f.2.1 + f.2.2).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h
    obtain ⟨f, hf, hf0⟩ := List.mem_map.1 h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
    have hu' := Finset.mem_toList.1 hu
    have e : c (u (jj u)) * t (jj u) + -(c (u (jj u)) * u (jj u)) = c (u (jj u)) * (t (jj u) - u (jj u)) := by ring
    simp only at hf0
    rw [e] at hf0
    rcases mul_eq_zero.1 hf0 with h1 | h1
    · exact (hc _).2.2 h1
    · exact hjj u hu' (sub_eq_zero.1 h1).symm
  set K := a t * (L.toList.map t).prod * (Fs.map fun f => f.1 * t f.2.1 + f.2.2).prod with hKdef
  have hK : K ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hat ?_) hRt
    apply List.prod_ne_zero
    intro h
    obtain ⟨j, hj, hj0⟩ := List.mem_map.1 h
    exact htL j (Finset.mem_toList.1 hj) hj0
  have hn : ∀ n : ℕ, ν K * ν (t j0) ^ n ≤ 1 := by
    intro n
    have := key (L.toList ++ List.replicate n j0) (by
      intro j hj
      rw [List.count_append]
      have : 1 ≤ L.toList.count j := List.count_pos_iff.2 (Finset.mem_toList.2 hj)
      omega)
    rw [lam_apply, Finset.sum_eq_single t (fun u hu hne => mul_eq_zero_of_right _
      (mul_eq_zero_of_right _ (hR0 u hu hne))) (fun h => absurd ht h)] at this
    have e : a t * (((L.toList ++ List.replicate n j0).map t).prod *
        (Fs.map fun f => f.1 * t f.2.1 + f.2.2).prod) = K * t j0 ^ n := by
      rw [hKdef, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]; ring
    rwa [e, Valuation.map_mul, Valuation.map_pow] at this
  by_contra hlt
  push_neg at hlt
  have hK0 : 0 < ν K := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff ν).2 hK)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (ν K)⁻¹ hlt
  have h1 : ν K * (ν K)⁻¹ < ν K * ν (t j0) ^ n := mul_lt_mul_of_pos_left hn' hK0
  rw [mul_inv_cancel₀ hK0.ne'] at h1
  exact absurd (hn n) (not_le.2 h1)
end UpperTheory.Esk.Fin0Aux
