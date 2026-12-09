-- Prove2me | Theorems.hex_44.hex_36.Thm_Hodge1Core_pellQ_odd
-- name    : Hodge1Core.pellQ_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:17:33.089073+00:00
-- url     : https://prove2.me/theorems/44365414-2114-5978-b68b-acb6bf353c05
-- title:
--   Pell Q odd (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.pellQ_odd` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L209-L210

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.pellQ_odd (k : Nat) : pellQ k % 2 = 1 := by sorry
