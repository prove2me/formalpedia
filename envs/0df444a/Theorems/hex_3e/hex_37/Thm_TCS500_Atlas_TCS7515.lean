-- Prove2me | Theorems.hex_3e.hex_37.Thm_TCS500_Atlas_TCS7515
-- name    : TCS500.Atlas.TCS7515
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:22.402671+00:00
-- url     : https://prove2.me/theorems/3e370156-aad1-5eb2-8183-83ac1504d571
-- title:
--   Hadamard matrices of every order divisible by four (TCS-7515)
-- statement:
--   For every positive integer $n$, does there exist a $4n$-by-$4n$ matrix $H$ whose entries belong to $\{-1,1\}$ and satisfy $HH^{\mathsf T}=4nI_{4n}$?
--
--   Matrix multiplication is over the real numbers. The superscript T means transpose, and $I_m$ is the m-by-m identity matrix. The displayed equation says that different rows have dot product zero; each row has squared length 4n. Such a sign matrix is called a Hadamard matrix. The target is existence at every stated order, with no efficiency requirement on a construction.
--
--   Give a Lean proof that the required sign matrix exists for every positive $n$. A refutation must give one multiple $4n$ for which every sign matrix fails the orthogonality equation.
-- source:
--   TCS-7515, Hadamard matrices of every order divisible by four, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7515. Ronan Egan; Ilias S. Kotsireas; Stephen London; Pádraig Ó Catháin Recent progress in the construction of Hadamard matrices, Version 2, 3 November 2026; existence conjecture and open problems. https://arxiv.org/abs/2610.27175. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.hadamard).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7515 :
    TCS500.Full.D.hadamard := by sorry
