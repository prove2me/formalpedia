-- Prove2me | solution 1 for UnitaryProducts.Prose.isHermitian_intervalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:40.48092+00:00
-- url     : https://prove2.me/submissions/178c7ff9-ff2d-4fe8-90d1-b0987a118760

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {K : ℝ → 𝕄} {a b : ℝ}
    (hi : IntervalIntegrable K volume a b)
    (hh : ∀ t ∈ uIcc a b, (K t).IsHermitian) :
    (∫ t in a..b, K t).IsHermitian := by
  change star (∫ t in a..b, K t) = ∫ t in a..b, K t
  have hstar := (starL ℝ : 𝕄 ≃L[ℝ] 𝕄).toContinuousLinearMap.intervalIntegral_comp_comm hi
  calc
    star (∫ t in a..b, K t) = ∫ t in a..b, star (K t) := hstar.symm
    _ = ∫ t in a..b, K t := intervalIntegral.integral_congr fun t ht ↦ (hh t ht).eq
end UnitaryProducts.Prose
