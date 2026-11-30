-- Prove2me | Theorems.hex_20.hex_4e.Thm_BN_lambdaSecond_ge_sInf_span_single_pair
-- name    : BN.lambdaSecond_ge_sInf_span_single_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:44.205869+00:00
-- url     : https://prove2.me/theorems/204e4b66-47cd-556f-8ba3-80d63d8a315a
-- title:
--   BN: lambda Second ge s Inf span single pair
-- statement:
--   **SP14.** Courant-Fischer comparison on a coordinate 2-plane:
--   `lambdaSecond` is at least the infimum of the Rayleigh form on `span {e i, e j}`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L261-L267
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L261-L267

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.lambdaSecond_ge_sInf_span_single_pair (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    sInf (rayleighOnSpanPair A i j) ≤ lambdaSecond hA := by sorry
