-- Prove2me | solution 1 for GlobalTheory.Harm.rowAdd_eq_self_of_forall_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:34:51.156877+00:00
-- url     : https://prove2.me/submissions/a371f7b3-3073-40d5-a5b0-927f277f7874

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [IsDomain R] [CharZero R] {t : T} {r r' : Fin p ⊕ Fin q}
    {P : Poly R T p q κ} (h : ∀ s : ℤ, rowAdd t r r' (s : R) P = P) (s : R) :
    rowAdd t r r' s P = P := by
  classical
  let Φ : Poly R T p q κ →ₐ[R] Polynomial (Poly R T p q κ) := aeval fun v =>
    Polynomial.C (X v) + if v.1 = t ∧ v.2.1 = r' then
      Polynomial.C (X (t, r, v.2.2)) * Polynomial.X else 0
  have hΦ (s : R) (Q : Poly R T p q κ) : (Φ Q).eval (C s) = rowAdd t r r' s Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Φ, algHom_C]
    | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
    | mul_X P v hP =>
      obtain ⟨t', r'', k⟩ := v
      rw [map_mul, map_mul, Polynomial.eval_mul, hP, rowAdd_X]
      congr 1
      simp only [Φ, aeval_X]
      split_ifs
      · rw [mul_comm (C s)]; simp
      · simp
  have : Φ P = Polynomial.C P := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun s : ℤ => (C (s : R) : Poly R T p q κ))
      ((C_injective _ _).comp Int.cast_injective) fun s => ?_)
    rw [Set.mem_setOf_eq, hΦ, h, Polynomial.eval_C]
  rw [← hΦ, this, Polynomial.eval_C]
end GlobalTheory.Harm
