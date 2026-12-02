-- Prove2me | Theorems.hex_36.hex_96.Thm_UnitaryProducts_Prose_jrs_bound_of_distinct_band_count
-- name    : UnitaryProducts.Prose.jrs_bound_of_distinct_band_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:06:22.101708+00:00
-- url     : https://prove2.me/theorems/36964dd6-8b0f-5fe2-af6a-ecaae285629d
-- title:
--   Prose: jrs bound of distinct band count
-- statement:
--   Section 3, the parenthesis after the JRS citation: a bound with the count of distinct
--   band eigenvalues implies the same bound with multiplicities counted.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L334-L343
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L334-L343

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.jrs_bound_of_distinct_band_count {A W P Q : 𝕄} (hA : A.IsHermitian)
    (S : Finset (Fin d)) {T : ℝ} (hT : 0 < T) {u v g : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hu0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ u s)
    (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ v s) (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s)
    (hJRS : ‖(1 - Q) * W * P‖ ≤ jrsFunctional (S.image hA.eigenvalues).card u v g / T) :
    ‖(1 - Q) * W * P‖ ≤ jrsFunctional S.card u v g / T := by sorry
