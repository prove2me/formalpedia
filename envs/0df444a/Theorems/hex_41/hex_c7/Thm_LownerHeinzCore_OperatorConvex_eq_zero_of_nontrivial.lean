-- Prove2me | Theorems.hex_41.hex_c7.Thm_LownerHeinzCore_OperatorConvex_eq_zero_of_nontrivial
-- name    : LownerHeinzCore.OperatorConvex.eq_zero_of_nontrivial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:22.064098+00:00
-- url     : https://prove2.me/theorems/41c7abe2-38a5-551c-a4f3-be24cb9d95fb
-- title:
--   Operator Convex: eq zero of nontrivial
-- statement:
--   The unrestricted predicate forces `f = 0` on every nontrivial C*-algebra.
--   The two midpoint tests use scalar elements `(x ± i) • 1` and `x • 1`, `(x + 2i) • 1`.
--   No continuity assumption on `f` is needed: real scalar elements have singleton spectra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L43-L73
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean#L43-L73

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
variable {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_17
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_21
attribute [local instance] LownerHeinzCore._p2m_local_instance_058c9a99cd_22

theorem LownerHeinzCore.OperatorConvex.eq_zero_of_nontrivial {f : ℝ → ℝ}
    (hf : OperatorConvex (𝓐 := 𝓐) f) : ∀ x, f x = 0 := by sorry
