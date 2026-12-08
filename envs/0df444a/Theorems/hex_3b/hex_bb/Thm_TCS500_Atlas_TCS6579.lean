-- Prove2me | Theorems.hex_3b.hex_bb.Thm_TCS500_Atlas_TCS6579
-- name    : TCS500.Atlas.TCS6579
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:24.199189+00:00
-- url     : https://prove2.me/theorems/3bbb379d-9f8c-5f4e-b004-540d4a4a4815
-- title:
--   Crouzeix’s sharp numerical-range inequality (TCS-6579)
-- statement:
--   Does the inequality
--
--   $$
--   \|p(A)\|_2\le 2\max_{z\in W(A)}|p(z)|
--   $$
--
--    hold for every integer $n\ge1$, every complex matrix $A\in\mathbb C^{n\times n}$ and every scalar polynomial $p\in\mathbb C[z]$?
--
--   The numerical range is $W(A)=\{x^*Ax:x\in\mathbb C^n,\ \|x\|_2=1\}$, where $x^*$ denotes conjugate transpose. The vector norm is Euclidean, and the induced matrix norm is $\|B\|_2=\max_{\|x\|_2=1}\|Bx\|_2$. For $p(z)=\sum_{j=0}^m c_jz^j$, set $p(A)=\sum_{j=0}^m c_jA^j$ with $A^0=I$. Compactness of $W(A)$ ensures that the scalar maximum exists.
--
--   The constant 2 must work for every dimension, scalar polynomial and matrix, including nonnormal and nondiagonalizable matrices. The inequality is an assertion about complex matrices, with no input-encoding convention. Allowing a matrix of polynomials $[p_{ij}]$ of arbitrary block size yields the stronger complete conjecture.
--
--   A Lean proof of the universal scalar-polynomial inequality establishes the affirmative answer recorded below. Its sharpness follows by taking $p(z)=z$ and the $2\times2$ matrix with a single nonzero entry $J_{12}=1$. Then $\|J\|_2=1$ and $\max_{z\in W(J)}|z|=1/2$.
-- source:
--   TCS-6579, Crouzeix’s sharp numerical-range inequality, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6579. Thomas Ransford; Felix L. Schwenninger Remarks on the Crouzeix–Palencia Proof that the Numerical Range is a (1+√2)-Spectral Set, Inherited reference; SIAM Journal on Matrix Analysis and Applications 39(1), 342–345; DOI 10.1137/17M1143757 https://ris.utwente.nl/ws/portalfiles/portal/171656886/17m1143757.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean (Atlas500.B.tcs6579).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6579 :
    Atlas500.B.tcs6579 := by sorry
