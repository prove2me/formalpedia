-- Prove2me | solution 1 for OptTwoSrcExt.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:42:24.964057+00:00
-- url     : https://prove2.me/submissions/6ff404ee-403c-4d43-9c88-9c0503cdda6c

import Mathlib
import Definitions.hex_91.hex_7b.Def_FuzzyExtractors_Hamming_Basic
import Definitions.hex_24.hex_44.Def_LowErrExt_indepPair

set_option autoImplicit false

open FuzzyExtractors.Hamming LowErrExt

namespace L44

section tv
variable {α β : Type} [Fintype α] [Fintype β]

lemma sd_eq (P Q : PMF β) : statDist P Q = 1 / 2 * ∑ x, |(P x).toReal - (Q x).toReal| := by
  unfold statDist; rw [tsum_fintype]

lemma sum_toReal (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma bind_toReal (P : PMF α) (K : α → PMF β) (b : β) :
    ((P.bind K) b).toReal = ∑ a, (P a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (P.apply_ne_top a) ((K a).apply_ne_top b))]
  simp [ENNReal.toReal_mul]

lemma tv_triangle (P Q R : PMF β) : statDist P R ≤ statDist P Q + statDist Q R := by
  simp only [sd_eq]
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro x _
  exact abs_sub_le _ _ _

lemma tv_bind_kernel (P Q : PMF α) (K : α → PMF β) :
    statDist (P.bind K) (Q.bind K) ≤ statDist P Q := by
  simp only [sd_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ b, |((P.bind K) b).toReal - ((Q.bind K) b).toReal|
      = ∑ b, |∑ a, ((P a).toReal - (Q a).toReal) * (K a b).toReal| := by
        apply Finset.sum_congr rfl; intro b _
        rw [bind_toReal, bind_toReal, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro a _; ring
    _ ≤ ∑ b, ∑ a, |(P a).toReal - (Q a).toReal| * (K a b).toReal := by
        apply Finset.sum_le_sum; intro b _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ a, |(P a).toReal - (Q a).toReal| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.mul_sum, sum_toReal, mul_one]

lemma tv_map (P Q : PMF α) (f : α → β) : statDist (P.map f) (Q.map f) ≤ statDist P Q := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact tv_bind_kernel P Q _

lemma unif_prod [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b =>
        PMF.pure (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
    · intro b' _ h; simp [h.symm]
    · simp
  · intro a' _ h
    rw [PMF.bind_apply, tsum_fintype]
    simp [h.symm]
  · simp

end tv

end L44

open L44 in
theorem solution {n d p q : ℕ} (ξ ζR kR : ℝ) (X Y : PMF (Fin n → Bool))
    (G : (Fin n → Bool) → (Fin n → Bool) → (Fin d → Bool))
    (EL : (Fin n → Bool) → (Fin d → Bool) → (Fin p → Bool))
    (ER : (Fin n → Bool) → (Fin d → Bool) → (Fin q → Bool))
    (hL : statDist ((indepPair X Y).map fun r => (r.2, G r.1 r.2, EL r.1 (G r.1 r.2)))
        (indepPair Y (PMF.uniformOfFintype ((Fin d → Bool) × (Fin p → Bool)))) ≤ ξ)
    (hER : IsStrongExtractor kR ζR ER) (hY : kR ≤ minEntropy Y) :
    statDist ((indepPair X Y).map fun r => (G r.1 r.2, EL r.1 (G r.1 r.2), ER r.2 (G r.1 r.2)))
        (PMF.uniformOfFintype ((Fin d → Bool) × (Fin p → Bool) × (Fin q → Bool))) ≤
      ξ + ζR := by
  set φ : (Fin n → Bool) × (Fin d → Bool) × (Fin p → Bool) →
      (Fin d → Bool) × (Fin p → Bool) × (Fin q → Bool) := fun t => (t.2.1, t.2.2, ER t.1 t.2.1)
    with hφ
  set K : (Fin q → Bool) × (Fin d → Bool) → PMF ((Fin d → Bool) × (Fin p → Bool) × (Fin q → Bool)) :=
    fun t => (PMF.uniformOfFintype (Fin p → Bool)).bind fun e => PMF.pure (t.2, e, t.1) with hK
  have e1 : ((indepPair X Y).map fun r => (G r.1 r.2, EL r.1 (G r.1 r.2), ER r.2 (G r.1 r.2))) =
      ((indepPair X Y).map fun r => (r.2, G r.1 r.2, EL r.1 (G r.1 r.2))).map φ := by
    rw [PMF.map_comp]; rfl
  have h1 := tv_map _ _ φ |>.trans hL
  have h2 := (tv_bind_kernel _ _ K).trans (hER Y hY)
  have e2 : (indepPair Y (PMF.uniformOfFintype ((Fin d → Bool) × (Fin p → Bool)))).map φ =
      (extractLaw ER Y).bind K := by
    rw [unif_prod]
    simp only [indepPair, extractLaw, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp, hφ, hK]
  have e3 : PMF.uniformOfFintype ((Fin d → Bool) × (Fin p → Bool) × (Fin q → Bool)) =
      ((extractLaw ER Y).bind fun y => (uniformBits q).map fun u => (u, y.2)).bind K := by
    rw [unif_prod, unif_prod]
    simp only [extractLaw, uniformBits, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp, hK,
      PMF.bind_const]
    congr 1; funext s
    rw [PMF.bind_comm]
  rw [e1, e3]
  rw [e2] at h1
  exact (tv_triangle _ _ _).trans (add_le_add h1 h2)
