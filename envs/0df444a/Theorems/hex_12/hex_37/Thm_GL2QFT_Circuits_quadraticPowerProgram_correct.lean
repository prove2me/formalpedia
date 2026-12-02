-- Prove2me | Theorems.hex_12.hex_37.Thm_GL2QFT_Circuits_quadraticPowerProgram_correct
-- name    : GL2QFT.Circuits.quadraticPowerProgram_correct
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T12:52:38.163358+00:00
-- url     : https://prove2.me/theorems/12371b61-a90a-58a0-b300-3b345f9307cc
-- title:
--   Correctness of quadratic-coordinate binary powering
-- statement:
--   Let $D$ describe $\mathbb F_q[\tau]$ with $\tau^2+u\tau+v=0$. Evaluation $(a,b)\mapsto a+b\tau$ and extraction of the two polynomial coefficients are inverse bijections. The packed coordinate code equals the original extension-field register code under this bijection. The explicit base-field binary-power program therefore satisfies
--   $$\operatorname{pm}(\operatorname{coords}(z),s,t)=\operatorname{coords}((z,s,t),h^s z^t),$$
--   $$\operatorname{es}(\operatorname{coords}(z),e)=\operatorname{coords}(z-h^e,e).$$
--   Here the first map retains its entire input, and the coordinate notation on its output acts on each extension-field component. The program performs $L=\lceil\log_2(q^2)\rceil$ square-and-multiply steps, using the bits of the exponent labels. These identities hold for every supplied field model and every input, including zero, exponent zero and characteristic two.
-- source:
--   Derived coordinate implementation of GL2QFT.Circuits.fq2_powMul_and_exp_uniform in the Quantum Fourier transform toolbox mission; quadratic polynomial-basis field model.

import Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.QuadraticPowerProgram

theorem GL2QFT.Circuits.quadraticPowerProgram_correct (D : FieldData) :
    (∀ z : D.Fq2,eval D (coords D z)=z) ∧
    (∀ x : Pair D,coords D (eval D x)=x) ∧
    (∀ x : Pair D,pairCode D x=fq2Code D (eval D x)) ∧
    (∀ x : PMNative D,pm D (pmCoords D x)=pmOutCoords D (pmNative D x)) ∧
    (∀ x : ESNative D,es D (esCoords D x)=esCoords D (esNative D x)) := by sorry
