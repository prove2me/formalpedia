-- Prove2me | solution 1 for UnitaryProducts.continuousOn_energy_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:49.496811+00:00
-- url     : https://prove2.me/submissions/81f3851b-3162-44e3-ab81-92526397c828

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {U : ℝ → 𝕄} {T c : ℝ} (hc : 0 < c)
    (hU : ContinuousOn U (Icc 0 T)) :
    ContinuousOn (fun t ↦ U (c * t)) (Icc 0 (T / c)) :=
  hU.comp (continuous_const.mul continuous_id).continuousOn fun _ hx ↦
    ⟨mul_nonneg hc.le hx.1, (le_div_iff₀' hc).mp hx.2⟩
end UnitaryProducts
