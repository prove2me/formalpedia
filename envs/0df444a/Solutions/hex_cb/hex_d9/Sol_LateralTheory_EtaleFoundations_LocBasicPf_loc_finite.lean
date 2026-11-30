-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.LocBasicPf.loc_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:00.553142+00:00
-- url     : https://prove2.me/submissions/b54a3d13-52e5-467b-bef9-6c6bfea9d018

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Theorems.hex_1e.hex_60.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_mono
import Theorems.hex_73.hex_10.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.LocBasicPf
namespace LateralTheory.EtaleFoundations.LocBasicPf
theorem _root_.solution (U : Scheme.{0}) (ι : Type) [Finite ι] (P : ι → ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (h : ∀ i, Loc U (P i)) : Loc U fun V g => ∀ i, P i V g := by
  haveI := Fintype.ofFinite ι
  exact loc_mono U _ _ (loc_finset U ι P h Finset.univ) (fun V g hg i => hg i (Finset.mem_univ i))
end LateralTheory.EtaleFoundations.LocBasicPf
