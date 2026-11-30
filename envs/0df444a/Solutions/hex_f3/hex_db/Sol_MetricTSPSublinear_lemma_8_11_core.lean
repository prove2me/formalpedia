-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_11_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:57.272813+00:00
-- url     : https://prove2.me/submissions/9f04a01a-8bb1-4ae9-befa-1eb137ed5811

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

theorem solution {n : ℕ} {ι : Type} [Fintype ι] (T : MTSP814.RTree (Fin n)) (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (hF : Pairwise fun i j => Disjoint (F i) (F j)) (o : ι → Fin n)
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, T.up (o j) a ⊆ H ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, MTSP811.AdmissibleR T d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', MTSP811.AdmissibleR T d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T.root, t' x ≤ ∑ x ∈ Finset.univ.erase T.root, t j x) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (MTSP811.discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (MTSP811.discretize σ (t j) x : ℝ)
        - 2 * MTSP811.tau T d σ F o (fun j => MTSP811.discretize σ (t j)) :=
  MTSP811.lemma_8_11 T d hsymm σ hσ m hUw hUd F hF o ho hFpar hFo H hHup hH1 hH2 lam r hlam hH3 t ht hopt
