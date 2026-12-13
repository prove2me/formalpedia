-- Prove2me | Theorems.hex_02.hex_83.Thm_MindUploadOpen_PolarBitflip_shellability_bitflip_invariant
-- name    : MindUploadOpen.PolarBitflip.shellability_bitflip_invariant
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:47:53.877262+00:00
-- url     : https://prove2.me/theorems/0283ae40-4fb7-5c13-84db-ecbb135b4f15
-- title:
--   Known result: bitflips of activity codes preserve shellability of the polar complex
-- statement:
--   For any neural code and any set of cells to flip, the polar complex after the bitflip is shellable if and only if the original polar complex is shellable. The empty code is treated the same way on both sides.
-- source:
--   Vladimir Itskov, Alex Kunin, and Zvi Rosen, Hyperplane Neural Codes and the Polar Complex, arXiv:1801.02304v3 (4 February 2019), https://arxiv.org/html/1801.02304v3 ; published in Topological Data Analysis, Abel Symposia 15 (2020), pp.343-369, https://vitskov.github.io/homepage/papers/HyperplaneNeuralCodesandthePolarComplexpdf.pdf . Section 2.3, paragraph following Definition 2.8: bitflips induce an isomorphism of polar complexes. Also used at the end of the proof of Theorem 5.1 in Section 7.2.

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

theorem MindUploadOpen.PolarBitflip.shellability_bitflip_invariant
    (n : ℕ) (C : Code n) (g : Finset (Fin n)) :
    PolarShellable (bitflip C g) ↔ PolarShellable C := by
  sorry
