-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_continuous_coeff_c94cfbe0609b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:53:31.39333+00:00
-- url     : https://prove2.me/submissions/ee98e7c2-a45f-477f-8964-6fc566472203

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
import Theorems.hex_e8.hex_30.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibreQ_eq_map_b2c6ad924024

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution (k : ℕ) (μ : Fin 3 →₀ ℕ) : Continuous (coeff μ (fibreQ k)) := by
  rw [fibreQ_eq_map, mapAlgHom_apply, coeff_map]
  exact (coeff μ (aeval (fun r : Fin 2 => ∑ i : Fin 3, X i * C (coordC r i)) (gMixed k))).continuous
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
