-- Prove2me | Theorems.hex_2b.hex_16.Thm_MindUploadOpen_CirculantNeuralEndomorphisms_pullback_bijection
-- name    : MindUploadOpen.CirculantNeuralEndomorphisms.pullback_bijection
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:17:29.180397+00:00
-- url     : https://prove2.me/theorems/2b166192-def3-5c6e-9b75-2cf7dc276f05
-- title:
--   Known correspondence: code maps and neural-ring endomorphisms
-- statement:
--   For a circulant code with 0<p<n, pullback by a code map sending each activity coordinate to one original coordinate or to constant 0 or 1 is a bijection onto the set of all neural-ring endomorphisms. Hence the two finite counts agree.
-- source:
--   Carina Curto and Nora Youngs, Neural ring homomorphisms and maps between neural codes, arXiv:1511.00255v3, 13 February 2019, https://arxiv.org/html/1511.00255v3 , Sections 2 and 3; also recalled in Section 4.1 of Gupta and Suhith. The pullback bijection restricted to the defining coordinate condition; the equality of the two cardinalities is its immediate finite-set consequence.

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem MindUploadOpen.CirculantNeuralEndomorphisms.pullback_bijection
    (n p : ℕ) (hp : 0 < p) (hpn : p < n) :
    Function.Bijective (neuralPullback n p) ∧
      endomorphismCount n p = codeMapCount n p := by
  sorry
