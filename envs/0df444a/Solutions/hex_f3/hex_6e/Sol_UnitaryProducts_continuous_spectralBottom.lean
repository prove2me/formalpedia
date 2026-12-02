-- Prove2me | solution 1 for UnitaryProducts.continuous_spectralBottom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:03.705706+00:00
-- url     : https://prove2.me/submissions/8f72f4be-8379-4a77-bf01-dc929c2efe6c

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution : Continuous (spectralBottom (d := d)) := by
  unfold spectralBottom
  exact continuous_norm.sub (((continuous_algebraMap ℝ 𝕄).comp continuous_norm).sub
    continuous_id).norm
end UnitaryProducts
