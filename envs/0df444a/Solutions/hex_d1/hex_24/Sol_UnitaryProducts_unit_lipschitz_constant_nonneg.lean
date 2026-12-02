-- Prove2me | solution 1 for UnitaryProducts.unit_lipschitz_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:40.776143+00:00
-- url     : https://prove2.me/submissions/62fb3525-16c3-4292-91d8-3da36d1e2df7

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {L : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H t - H s‖ ≤ L * |t - s|) : 0 ≤ L := by
  simpa using (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one)
    1 (right_mem_Icc.mpr zero_le_one))
end UnitaryProducts
