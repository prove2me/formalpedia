-- Prove2me | Theorems.hex_3c.hex_db.Thm_QAlgorithms_Papers_Independent_Intake100_P53_direct_reconciliation_core
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.direct_reconciliation_core
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:37:39.534682+00:00
-- url     : https://prove2.me/theorems/3cdb4e9a-c6d9-546a-bf23-1d183b8f0962
-- title:
--   Unitary equivalence, spectrum and entropy core of direct reconciliation
-- statement:
--   For every `BinaryProductModel` $M$, the two direct-reconciliation matrices
--   `productDR M false` and `productDR M true` are unitarily equivalent; each has
--   characteristic polynomial
--   $X^2\prod_{k\in\mathrm{Fin}\,2}(X-\varepsilon_k)$ with
--   $\varepsilon_k=\texttt{conditionalSpectrum } M.q\,M.e\,k$; their von Neumann entropies
--   agree and equal $-\sum_k \varepsilon_k\log_2\varepsilon_k$; and `productHolevoDR M`
--   equals $S(\texttt{productMixture } M)-S(\texttt{productDR } M\ \mathrm{false})$.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII A, eqs. (45)--(49), pp. 7--8: direct-reconciliation conditional density matrices, unitary equivalence, conditional spectrum/entropy and Holevo formula; Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.direct_reconciliation.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem direct_reconciliation_core (M : BinaryProductModel) :
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productDR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productDR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ i, (productDR M i).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.q M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productDR M false) = QAlgorithms.vnEntropy (productDR M true) ∧
    QAlgorithms.vnEntropy (productDR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.q M.e k * Real.logb 2 (conditionalSpectrum M.q M.e k)) ∧
    productHolevoDR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productDR M false) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
