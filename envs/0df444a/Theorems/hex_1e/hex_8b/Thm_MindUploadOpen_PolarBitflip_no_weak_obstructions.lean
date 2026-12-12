-- Prove2me | Theorems.hex_1e.hex_8b.Thm_MindUploadOpen_PolarBitflip_no_weak_obstructions
-- name    : MindUploadOpen.PolarBitflip.no_weak_obstructions
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:48:19.01921+00:00
-- url     : https://prove2.me/theorems/1e8bcccc-bd1f-5d27-89fb-4438e9d36540
-- title:
--   Known result 5(1): from shellability to absence of weak local obstructions
-- statement:
--   If the polar complex is shellable, then in every bitflipped code, the geometric realization of the link of each face that lies in the subset closure but is not a codeword is contractible.
-- source:
--   Vladimir Itskov, Alex Kunin, and Zvi Rosen, Hyperplane Neural Codes and the Polar Complex, arXiv:1801.02304v3 (4 February 2019), https://arxiv.org/html/1801.02304v3 ; published in Topological Data Analysis, Abel Symposia 15 (2020), pp.343-369, https://vitskov.github.io/homepage/papers/HyperplaneNeuralCodesandthePolarComplexpdf.pdf . Theorem 5(1), proof in Section 7.2, and Definition 3.4. Contractibility is asserted for the geometric realization, without assuming collapsibility.

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

theorem MindUploadOpen.PolarBitflip.no_weak_obstructions
    (n : ℕ) (C : Code n) (hC : PolarShellable C) :
    NoWeakBitflip C := by
  sorry
