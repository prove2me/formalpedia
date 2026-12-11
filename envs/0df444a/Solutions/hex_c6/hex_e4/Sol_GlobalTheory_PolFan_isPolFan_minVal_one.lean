-- Prove2me | solution 1 for GlobalTheory.PolFan.isPolFan_minVal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:53:42.113193+00:00
-- url     : https://prove2.me/submissions/b7a9e0e3-0034-4f77-bd65-83de5b35eadf

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_c5.hex_37.Thm_GlobalTheory_PolFan_isPolFanOn_of_subsingleton
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_PolFan_isPolFanOn_minVal_int
import Theorems.hex_78.hex_a0.Thm_GlobalTheory_PolFan_subsingleton_or_equiv_int
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
namespace GlobalTheory.PolFan
theorem _root_.solution : IsPolFan id 1 (InvFun.minVal ℤ) := fun X _ _ _ _ hX => by
  rcases subsingleton_or_equiv_int X hX with h | ⟨⟨e⟩⟩
  · exact isPolFanOn_of_subsingleton
  · exact isPolFanOn_minVal_int.of_equiv e
end GlobalTheory.PolFan
