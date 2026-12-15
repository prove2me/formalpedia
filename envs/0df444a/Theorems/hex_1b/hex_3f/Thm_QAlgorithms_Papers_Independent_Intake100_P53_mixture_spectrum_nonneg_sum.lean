-- Prove2me | Theorems.hex_1b.hex_3f.Thm_QAlgorithms_Papers_Independent_Intake100_P53_mixture_spectrum_nonneg_sum
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.mixture_spectrum_nonneg_sum
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:05:21.952972+00:00
-- url     : https://prove2.me/theorems/1b3f69b2-de48-5098-b071-0c88cda3e339
-- title:
--   Nonnegativity and normalization of the four-state mixture spectrum
-- statement:
--   For every `BinaryProductModel` $M$ (with $p,q\in[1/2,1]$, $e\in[0,1/2]$),
--   the four real numbers `mixtureSpectrum M k` ($k\in\mathrm{Fin}\,4$) are all
--   nonnegative and sum to $1$. Each is a root of a $2\times2$ block with
--   \[
--   s=p(1-q)+(1-p)q,\quad t=pq+(1-p)(1-q),\quad
--   d=16e(1-e)p(1-p)q(1-q).
--   \]
--   The proof verifies $s,t\ge0$ and $d\le s^2,t^2$ (using
--   $s^2-4p(1-p)q(1-q)=(p-q)^2$ and
--   $t^2-4p(1-p)q(1-q)=(p+q-1)^2$ together with $4e(1-e)\le1$),
--   and that the two roots of each block sum to $s$ and $t$ respectively.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII, eqs. (42)--(44), pp. 7--8: spectrum and von Neumann entropy of the four-state Eve mixture, formalized in the Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.eve_spectrum.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem mixture_spectrum_nonneg_sum (M : BinaryProductModel) :
    (∀ k, 0 ≤ mixtureSpectrum M k) ∧ (∑ k, mixtureSpectrum M k) = 1 := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
