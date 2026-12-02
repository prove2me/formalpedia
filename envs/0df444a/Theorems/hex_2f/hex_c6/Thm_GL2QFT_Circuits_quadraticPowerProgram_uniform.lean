-- Prove2me | Theorems.hex_2f.hex_c6.Thm_GL2QFT_Circuits_quadraticPowerProgram_uniform
-- name    : GL2QFT.Circuits.quadraticPowerProgram_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T12:52:38.842037+00:00
-- url     : https://prove2.me/theorems/2fc617e9-3b8c-594d-88d2-41f1e9d14fba
-- title:
--   Uniform circuits for the explicit quadratic-coordinate programs
-- statement:
--   The two explicit coordinate programs have uniform Clifford+T implementations on the packed coefficient-word registers. They compute the base-field program for a quadratic extension with $\tau^2+u\tau+v=0$, whose multiplication instruction is
--   $$(a,b)(c,d)=(ac-vbd,\ ad+bc-ubd).$$
--   The power routine starts with current square $x$ and accumulator $(1,0)$. For each of the $L=\lceil\log_2(q^2)\rceil$ exponent bits it squares the current square and conditionally multiplies the accumulator by the previous square. The first map retains the input and appends the product of two such powers; the second overwrites the coefficient pair by subtracting a power of the supplied generator. The coefficients of the quadratic modulus and the generator are read from the field-data code. All arithmetic instructions operate in the base field.
--
--   The circuit family must have polynomially many gates in $\log q$ and precision, admit a polynomial-time classical printer on all input strings, and clear every temporary register. It must work for all field data, including $q=2$, with operator error at most $2^{-k}$. Correctness of the coordinate algorithm and its relation to the original extension-field maps is a separate proved theorem.
-- source:
--   Derived explicit base-field implementation task for GL2QFT.Circuits.fq2_powMul_and_exp_uniform, Quantum Fourier transform toolbox mission.

import Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.QuadraticPowerProgram

theorem GL2QFT.Circuits.quadraticPowerProgram_uniform :
    UniformlyImplementsOn (fun _=>True) pmInCode pmOutCode (fun D=>permMat (pm D)) ∧
    UniformlyImplementsOn (fun _=>True) esCode esCode (fun D=>permMat (es D)) := by sorry
