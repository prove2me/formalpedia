-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_mem_of_unitary_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:58:54.229551+00:00
-- url     : https://prove2.me/submissions/ace367d7-9b00-4abc-9787-bf6f262169c5

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_Harm_colDerM_add
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_Harm_colDerM_smul
import Theorems.hex_41.hex_1b.Thm_GlobalTheory_Harm_colDerM_single
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_Harm_blockMat_mul_star
import Theorems.hex_37.hex_74.Thm_GlobalTheory_Harm_blockMat_conj_single
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_Harm_colLie_diag_mem_of_unitary
import Theorems.hex_14.hex_fa.Thm_GlobalTheory_Harm_colDerM_mem_of_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
namespace GlobalTheory.Harm
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p q n : ℕ}
    (W : Submodule ℂ (GlobalTheory.Harm.Poly ℂ ι p q (Fin n))),
    (∀ g : ι → GL (Fin n) ℂ, (∀ t, (g t : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ∀ w ∈ W, GlobalTheory.Harm.colActHom g w ∈ W) →
    ∀ (t : ι) (k l : Fin n), ∀ w ∈ W, GlobalTheory.Harm.colLie ℂ p q t k l w ∈ W := by
  intro ι _ _ p q n W hW t k l w hw
  let S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {X | ∀ w ∈ W, colDerM (p := p) (q := q) t X w ∈ W}
      add_mem' := fun {X Y} hX hY w hw => by
        rw [Set.mem_setOf_eq] at hX hY
        rw [colDerM_add, Derivation.add_apply]; exact W.add_mem (hX w hw) (hY w hw)
      zero_mem' := fun w _ => by
        have : colDerM (p := p) (q := q) t (0 : Matrix (Fin n) (Fin n) ℂ) =
            (0 : ℂ) • colDerM t 0 := by rw [← colDerM_smul, zero_smul]
        rw [this, zero_smul, Derivation.zero_apply]; exact W.zero_mem
      smul_mem' := fun c X hX w hw => by
        rw [Set.mem_setOf_eq] at hX
        rw [colDerM_smul, Derivation.smul_apply]; exact W.smul_mem c (hX w hw) }
  have hdiag : ∀ m : Fin n, single m m (1 : ℂ) ∈ S := fun m w hw => by
    rw [colDerM_single]; exact colLie_diag_mem_of_unitary W hW t m hw
  have hconj : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (hM : M * star M = 1) (X : Matrix (Fin n) (Fin n) ℂ),
      X ∈ S → M * X * star M ∈ S := fun M hM X hX =>
    colDerM_mem_of_conj W hW t (unitaryGL M hM) (mem_unitaryGroup_iff.mpr hM) X hX
  change colDer ℂ p q t k l w ∈ W
  rw [← colDerM_single]
  revert w
  change single l k (1 : ℂ) ∈ S
  by_cases hkl : k = l
  · subst hkl; exact hdiag k
  have hA := hconj (blockMat k l (3/5) (4/5) (-4/5))
    (blockMat_mul_star hkl (by simp [Complex.ext_iff]; norm_num) (by simp [Complex.ext_iff]; norm_num)
      (by simp [Complex.ext_iff]; norm_num)) _ (hdiag k)
  have hB := hconj (blockMat k l (3/5) (4/5 * Complex.I) (4/5 * Complex.I))
    (blockMat_mul_star hkl (by simp [Complex.ext_iff]; norm_num) (by simp [Complex.ext_iff]; norm_num)
      (by simp [Complex.ext_iff]; norm_num)) _ (hdiag k)
  rw [blockMat_conj_single hkl] at hA hB
  have key : single l k (1 : ℂ) =
      (25 / 24 : ℂ) • ((3 / 5 * star (3 / 5 : ℂ)) • single k k (1 : ℂ) + (3 / 5 * star (4 / 5 : ℂ)) • single k l 1 +
        (4 / 5 * star (3 / 5 : ℂ)) • single l k 1 + (4 / 5 * star (4 / 5 : ℂ)) • single l l 1) -
      (3 / 8 : ℂ) • single k k 1 - (2 / 3 : ℂ) • single l l 1 -
      (25 / 24 * Complex.I) • ((3 / 5 * star (3 / 5 : ℂ)) • single k k (1 : ℂ) +
        (3 / 5 * star (4 / 5 * Complex.I)) • single k l 1 +
        (4 / 5 * Complex.I * star (3 / 5 : ℂ)) • single l k 1 +
        (4 / 5 * Complex.I * star (4 / 5 * Complex.I)) • single l l 1) +
      (3 / 8 * Complex.I) • single k k 1 + (2 / 3 * Complex.I) • single l l 1 := by
    match_scalars <;> simp [Complex.ext_iff] <;> norm_num
  rw [key]
  exact S.add_mem (S.add_mem (S.sub_mem (S.sub_mem (S.sub_mem (S.smul_mem _ hA) (S.smul_mem _ (hdiag k)))
    (S.smul_mem _ (hdiag l))) (S.smul_mem _ hB)) (S.smul_mem _ (hdiag k))) (S.smul_mem _ (hdiag l))
end GlobalTheory.Harm
