-- Prove2me | solution 1 for SignSymRat.Hierarchy.theorem_4_7_i_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:27.702984+00:00
-- url     : https://prove2.me/submissions/3269efe0-7f0d-4e16-ac36-9b7568124f4c

import Definitions.hex_d5.hex_b2.Def_SignSymRat_Hierarchy_SparseQM
import Theorems.hex_3a.hex_9e.Thm_SemialgebraicSDP_Psatz_gram_psd_isSumSq
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial SemialgebraicSDP.Psatz SignSymRat.Hierarchy

private theorem monVec_degree {n d : ℕ} (a : Mon n d) :
    (monVec n d a).totalDegree ≤ d := by
  rw [monVec, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0),
    Mon.toFinsupp, Finsupp.equivFunOnFinite_symm_sum]
  exact a.property

private theorem gramPoly_degree {n d : ℕ} (G : Matrix (Mon n d) (Mon n d) ℝ) :
    (gramPoly G).totalDegree ≤ 2 * d := by
  unfold gramPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply MvPolynomial.totalDegree_finsetSum_le
  intro b hb
  have ha' := monVec_degree a
  have hb' := monVec_degree b
  have h1 := MvPolynomial.totalDegree_mul (monVec n d a) (C (G a b))
  have h2 := MvPolynomial.totalDegree_mul (monVec n d a * C (G a b)) (monVec n d b)
  simp only [MvPolynomial.totalDegree_C] at h1
  omega

private theorem sparseQM_sub_truncQM {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n →₀ ℕ)) (k : ℕ)
    (hk : ∀ j, halfDeg (g j) ≤ k) : sparseQM g A k ⊆ truncQM g k := by
  rintro f ⟨G0, G, hG0, hG, hf⟩
  refine ⟨gramPoly G0, (fun j => gramPoly (G j)),
    SemialgebraicSDP.Psatz.gram_psd_isSumSq G0 hG0.1, gramPoly_degree G0, ?_, hf⟩
  intro j
  refine ⟨SemialgebraicSDP.Psatz.gram_psd_isSumSq (G j) (hG j).1, ?_⟩
  change (gramPoly (G j) * g j).totalDegree ≤ 2 * k
  have hgram := gramPoly_degree (G j)
  have hmul := MvPolynomial.totalDegree_mul (gramPoly (G j)) (g j)
  have hj := hk j
  have hhalf : (g j).totalDegree ≤ 2 * halfDeg (g j) := by
    unfold halfDeg
    omega
  have hbound : 2 * (k - halfDeg (g j)) + (g j).totalDegree ≤ 2 * k := by omega
  exact hmul.trans ((Nat.add_le_add_right hgram _).trans hbound)

theorem solution {n m N : ℕ} (P : SRFO n m N) [NeZero N] :
    ∀ k : ℕ, P.dmin ≤ k → P.rhoSK k ≤ P.rhoK k := by
  classical
  intro k hk
  have hdeg : ∀ j, halfDeg (P.g j) ≤ k := by
    intro j
    have hs : halfDeg (P.g j) ≤ Finset.univ.sup (fun j : Fin m => halfDeg (P.g j)) :=
      Finset.le_sup (f := fun j : Fin m => halfDeg (P.g j)) (Finset.mem_univ j)
    exact hs.trans ((le_max_right _ _).trans hk)
  unfold SRFO.rhoSK SRFO.rhoK
  apply sSup_le_sSup
  rintro z ⟨c, ⟨h, hh⟩, rfl⟩
  refine ⟨c, ⟨h, ?_⟩, rfl⟩
  refine ⟨sparseQM_sub_truncQM P.g (P.Aset 0) k hdeg hh.1, ?_⟩
  intro i hi
  exact ⟨sparseQM_sub_truncQM P.g (P.Aset i) k hdeg (hh.2 i hi).1,
    (hh.2 i hi).2.2⟩
