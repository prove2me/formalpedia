-- Prove2me | solution 1 for SemialgebraicSDP.Psatz.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:27:39.420182+00:00
-- url     : https://prove2.me/submissions/fa00a925-377c-4dc4-845f-783ff5a735af

import Mathlib
import Definitions.hex_d4.hex_86.Def_SemialgebraicSDP_Psatz_Cone
import Definitions.hex_7a.hex_d4.Def_SemialgebraicSDP_Psatz_Gram
import Definitions.hex_0c.hex_44.Def_SemialgebraicSDP_Psatz_SDP
import Theorems.hex_96.hex_35.Thm_SemialgebraicSDP_Psatz_theorem_4_6_sufficiency
import Theorems.hex_1a.hex_bb.Thm_SemialgebraicSDP_Psatz_theorem_4_6_positivstellensatz
import Theorems.hex_3a.hex_9e.Thm_SemialgebraicSDP_Psatz_gram_psd_isSumSq
import Theorems.hex_a8.hex_e1.Thm_SemialgebraicSDP_Psatz_isSumSq_exists_gram
import Theorems.hex_db.hex_23.Thm_SemialgebraicSDP_Psatz_cone_squarefree_form

namespace SemialgebraicSDP.Psatz

open MvPolynomial

theorem sound_5_1 {n s t u : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (g : Fin t → MvPolynomial (Fin n) ℝ) (h : Fin u → MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hd : PsatzSDPFeasible f g h d) : psatzSet f g h = ∅ := by
  obtain ⟨Q, q, hQ, -, hsum⟩ := hd
  refine theorem_4_6_sufficiency f g h ⟨_, ?_, _, ?_, _, ?_, hsum⟩
  · exact (cone_squarefree_form f _).2 ⟨fun T => gramPoly (Q T),
      fun T => gram_psd_isSumSq _ (hQ T), rfl⟩
  · exact Submonoid.prod_mem _ fun k _ =>
      Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self k)) _
  · exact Ideal.sum_mem _ fun l _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self l))

theorem deg_c_le {n t : ℕ} (g : Fin t → MvPolynomial (Fin n) ℝ) (d : ℕ) (e : Fin t → ℕ) :
    (∏ k, g k ^ (2 * d - e k)).totalDegree ≤ 2 * d * ∑ k, (g k).totalDegree := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (totalDegree_pow _ _).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem deg_csq_mul_le {n t : ℕ} (g : Fin t → MvPolynomial (Fin n) ℝ) (d : ℕ)
    (c x : MvPolynomial (Fin n) ℝ) (hc : c.totalDegree ≤ 2 * d * ∑ k, (g k).totalDegree)
    (hx : x.totalDegree ≤ 2 * d) :
    (c ^ 2 * x).totalDegree ≤ 2 * sdpHalfDegree g d := by
  unfold sdpHalfDegree
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_pow c 2
  nlinarith

theorem complete_5_1 {n s t u : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (g : Fin t → MvPolynomial (Fin n) ℝ) (h : Fin u → MvPolynomial (Fin n) ℝ)
    (hempty : psatzSet f g h = ∅) : ∃ d₀ : ℕ, ∀ d ≥ d₀, PsatzSDPFeasible f g h d := by
  obtain ⟨F, hF, G, hG, H, hH, hFGH⟩ := theorem_4_6_positivstellensatz f g h hempty
  obtain ⟨p, hp, rfl⟩ := (cone_squarefree_form f F).1 hF
  obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hG
  obtain ⟨r, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hH
  refine ⟨∑ k, e k + ∑ T, (p T).totalDegree + ∑ l, (r l).totalDegree, fun d hd => ?_⟩
  have he : ∀ k, e k ≤ 2 * d := fun k => by
    have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hpd : ∀ T, (p T).totalDegree ≤ 2 * d := fun T => by
    have := Finset.single_le_sum (f := fun T => (p T).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ T)
    omega
  have hrd : ∀ l, (r l).totalDegree ≤ 2 * d := fun l => by
    have := Finset.single_le_sum (f := fun l => (r l).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega
  set c := ∏ k, g k ^ (2 * d - e k) with hc_def
  have hc := deg_c_le g d e
  rw [← hc_def] at hc
  have hcG : c * ∏ k, g k ^ e k = ∏ k, g k ^ (2 * d) := by
    rw [hc_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (he k)]
  have hex : ∀ T, ∃ Q : Matrix (Mon n (sdpHalfDegree g d)) (Mon n (sdpHalfDegree g d)) ℝ,
      Q.PosSemidef ∧ c ^ 2 * p T = gramPoly Q := fun T =>
    isSumSq_exists_gram _ ((by rw [sq]; exact IsSumSq.mul_self c : IsSumSq (c ^ 2)).mul (hp T)) (deg_csq_mul_le g d c _ hc (hpd T))
  choose Q hQ hQeq using hex
  refine ⟨Q, fun l => c ^ 2 * r l, hQ, fun l => deg_csq_mul_le g d c _ hc (hrd l), ?_⟩
  have key := congrArg (fun z => c ^ 2 * z) hFGH
  simp only [mul_zero] at key
  rw [← key, ← hcG]
  simp only [← hQeq, mul_add, Finset.mul_sum, mul_pow, mul_assoc]

end SemialgebraicSDP.Psatz

open SemialgebraicSDP.Psatz MvPolynomial in
theorem solution {n s t u : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (g : Fin t → MvPolynomial (Fin n) ℝ) (h : Fin u → MvPolynomial (Fin n) ℝ) :
    (∀ d : ℕ, PsatzSDPFeasible f g h d → psatzSet f g h = ∅) ∧
      (psatzSet f g h = ∅ → ∃ d₀ : ℕ, ∀ d ≥ d₀, PsatzSDPFeasible f g h d) :=
  ⟨SemialgebraicSDP.Psatz.sound_5_1 f g h, SemialgebraicSDP.Psatz.complete_5_1 f g h⟩
