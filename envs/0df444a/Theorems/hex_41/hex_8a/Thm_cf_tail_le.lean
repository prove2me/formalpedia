-- Prove2me | Theorems.hex_41.hex_8a.Thm_cf_tail_le
-- name    : cf_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:07:26.771506+00:00
-- url     : https://prove2.me/theorems/418a1d9a-8ce8-5877-a493-b807d9af7aca
-- title:
--   cf tail le: cf tail le
-- statement:
--   **Tail bound** for the Fourier coefficients of a periodic `C¹` function with `|f'| ≤ B`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2245-L2280
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2245-L2280

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem cf_tail_le {f f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : f (2 * π) = f 0) {B : ℝ} (hB : ∀ θ, ‖f' θ‖ ≤ B) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℤ => if N < m.natAbs then ‖cf f m‖ else 0) ∧
      ∑' m : ℤ, (if N < m.natAbs then ‖cf f m‖ else 0) ≤
        t * B ^ 2 / 2 + (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by sorry
