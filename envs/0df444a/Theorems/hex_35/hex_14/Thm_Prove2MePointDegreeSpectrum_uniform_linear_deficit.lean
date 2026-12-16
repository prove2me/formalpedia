-- Prove2me | Theorems.hex_35.hex_14.Thm_Prove2MePointDegreeSpectrum_uniform_linear_deficit
-- name    : Prove2MePointDegreeSpectrum.uniform_linear_deficit
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:32:04.610248+00:00
-- url     : https://prove2.me/theorems/3514dd85-7f6b-596b-befa-ee86558fdfc3
-- title:
--   Explicit point-degree bound in every finite linear space
-- statement:
--   For every nontrivial finite linear space with n≥3 points and f distinct point degrees, 17f+13≤16n. [Original source](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ErdosGyarfasSpectrumTheorems.lean)
-- source:
--   András Gyárfás, Erdős Problems on Irregularities of Line Sizes and Point Degrees, §3, Problems 2 and 3, https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf

import Definitions.hex_7c.hex_6d.Def_Prove2MePointDegreeSpectrum

open Prove2MePointDegreeSpectrum

open scoped BigOperators

theorem Prove2MePointDegreeSpectrum.uniform_linear_deficit (n : ℕ) (hn : 3 ≤ n) (lines : Finset (Finset (Fin n))) (h : LinearSpace lines) :
    17 * degreeSpectrum lines + 13 ≤ 16 * n := by sorry
