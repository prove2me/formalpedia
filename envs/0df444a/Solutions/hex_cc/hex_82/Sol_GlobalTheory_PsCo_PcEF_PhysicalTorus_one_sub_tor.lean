-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.PhysicalTorus.one_sub_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:29:05.749476+00:00
-- url     : https://prove2.me/submissions/cd8ff56d-67d3-4c34-ad31-468eb349e5f3

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_tor_ne
import Theorems.hex_a6.hex_9a.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_star_tor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}
namespace GlobalTheory.PsCo.PcEF.PhysicalTorus
theorem _root_.solution (θ : Fin n → ℝ) (i a : Fin n) :
    1 - tor θ i * star (tor θ a) = -1 * (tor θ i - tor θ a) * (tor θ a)⁻¹ := by
  rw [star_tor]
  have h := mul_inv_cancel₀ (tor_ne θ a)
  linear_combination -h
end GlobalTheory.PsCo.PcEF.PhysicalTorus
