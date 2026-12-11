-- Prove2me | solution 1 for DiscreteGroups.T1.G.integral_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:25.509819+00:00
-- url     : https://prove2.me/submissions/c36d25f9-c3a8-4c80-a083-e9b361255418

import Definitions.hex_1f.hex_ba.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ExistsBumpOne
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_44.hex_e3.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableShift
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_c8.hex_5c.Thm_GroundTheory_LocalField_integral_comp_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (v : ℝ → F') (r c : ℝ) (hc : 0 < c) :
    ∫ s : ℝ, v (r - s * c) = c⁻¹ • ∫ u : ℝ, v u := by
  have h1 : (fun s : ℝ => v (r - s * c)) = fun s => (fun u => v (r - u)) (c * s) := by
    funext s
    show v (r - s * c) = v (r - c * s)
    rw [mul_comm]
  rw [h1, Measure.integral_comp_mul_left (fun u => v (r - u)) c, integral_sub_left_eq_self (fun u => v u) volume r,
    abs_of_pos (inv_pos.2 hc)]
end DiscreteGroups.T1.G
