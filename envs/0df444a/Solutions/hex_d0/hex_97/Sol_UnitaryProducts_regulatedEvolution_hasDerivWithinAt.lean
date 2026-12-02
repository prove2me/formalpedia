-- Prove2me | solution 1 for UnitaryProducts.regulatedEvolution_hasDerivWithinAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:32.887053+00:00
-- url     : https://prove2.me/submissions/cdae48e3-3270-4ea3-a5b3-bbd7c0bc9ce7

module
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ}
    (hT : 0 ≤ T) (hreg : Regulated H 0 T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hc : ContinuousWithinAt H (Icc 0 T) t) :
    HasDerivWithinAt (regulatedEvolution hT hreg hH)
      (-I • (H t * regulatedEvolution hT hreg hH t)) (Icc 0 T) t :=
  hasDerivWithinAt_integral_evolution hreg (exists_evolution_of_regulated hT hreg hH).choose_spec.1
    (exists_evolution_of_regulated hT hreg hH).choose_spec.2.2.2.1 ht hc
end UnitaryProducts
