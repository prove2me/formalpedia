-- Prove2me | Theorems.hex_0f.hex_ed.Thm_RefractedLevy2010_Bridges_positiveResidueNodalPolynomial
-- name    : RefractedLevy2010.Bridges.positiveResidueNodalPolynomial
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:59.943734+00:00
-- url     : https://prove2.me/theorems/0fedffdf-573d-5055-8291-6149c73d49f3
-- title:
--   Clear poles using the nodal polynomial and track its leading term
-- statement:
--   Clear poles using the nodal polynomial and track its leading term.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open Polynomial Finset Set
open scoped BigOperators Polynomial
noncomputable section

theorem RefractedLevy2010.Bridges.positiveResidueNodalPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (c : ℝ) (hc : c ≠ 0) :
    let s : Finset ι := Finset.univ
    let N := Lagrange.nodal s a
    let Q := C c*N-∑ i ∈ s,C (b i)*Lagrange.nodal (s.erase i) a
    Q.degree = #s ∧ Q.leadingCoeff = c ∧
    ∀ t : ℝ, (∀ i,t ≠ a i) →
      Q.eval t = N.eval t*(c-∑ i,b i/(t-a i))  := by sorry
