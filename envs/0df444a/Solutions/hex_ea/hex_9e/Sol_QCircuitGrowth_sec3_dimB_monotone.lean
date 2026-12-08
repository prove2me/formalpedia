-- Prove2me | solution 1 for QCircuitGrowth.sec3_dimB_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:12:04.23681+00:00
-- url     : https://prove2.me/submissions/c92b2747-4e5a-4593-b560-9e2aaf8b3c4e

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

open QCircuitGrowth

lemma qcgm_embed_one {n : ℕ} (i j : Fin n) : embed i j (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext x y
  simp only [embed, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ¬ (∀ l, x l = y l) := fun h => hxy (funext h)
    rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso
      apply hne
      intro l
      by_cases hli : l = i
      · subst hli
        have := congrArg Fin.val h2
        simp only [enc] at this
        apply Fin.ext; omega
      · by_cases hlj : l = j
        · subst hlj
          have := congrArg Fin.val h2
          simp only [enc] at this
          apply Fin.ext; omega
        · exact h1 l hli hlj
    · rfl
    · rfl

lemma qcgm_blockMat_one {n : ℕ} (B : Architecture n) : blockMat B (fun _ => 1) = 1 := by
  simp [blockMat, qcgm_embed_one]

lemma qcgm_UB_succ {n : ℕ} (B : Architecture n) (k : ℕ) : UB B k ⊆ UB B (k + 1) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨fun i => if h : (finProdFinEquiv.symm i).1.val < k then
      x (finProdFinEquiv (⟨(finProdFinEquiv.symm i).1.val, h⟩, (finProdFinEquiv.symm i).2)) else 1, ?_⟩
  simp only [F, constructMat]
  rw [List.ofFn_succ', List.prod_concat]
  have hlast : blockMat B (fun t => ((if h : (finProdFinEquiv.symm (finProdFinEquiv (Fin.last k, t))).1.val < k then
      x (finProdFinEquiv (⟨(finProdFinEquiv.symm (finProdFinEquiv (Fin.last k, t))).1.val, h⟩,
        (finProdFinEquiv.symm (finProdFinEquiv (Fin.last k, t))).2)) else 1 : SU4) :
        Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by
    simp only [Equiv.symm_apply_apply, Fin.val_last, lt_irrefl, dite_false]
    simpa using qcgm_blockMat_one B
  rw [hlast, mul_one]
  congr 1
  apply List.ofFn_inj.2
  funext j
  congr 1
  funext t
  simp [Equiv.symm_apply_apply, j.isLt]

lemma qcgm_dimSet_mono {n : ℕ} {A A' : Set (MatN n)} (h : A ⊆ A') : dimSet A ≤ dimSet A' := by
  have hI : vanishing A' ≤ vanishing A :=
    MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono h)
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hI) (Ideal.Quotient.factor_surjective hI)

theorem solution {n : ℕ} (B : Architecture n) : Monotone (dimB B) :=
  monotone_nat_of_le_succ fun k => qcgm_dimSet_mono (qcgm_UB_succ B k)
