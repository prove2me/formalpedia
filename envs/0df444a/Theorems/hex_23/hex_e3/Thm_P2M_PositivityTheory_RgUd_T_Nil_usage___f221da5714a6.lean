-- Prove2me | Theorems.hex_23.hex_e3.Thm_P2M_PositivityTheory_RgUd_T_Nil_usage___f221da5714a6
-- name    : P2M_PositivityTheory_RgUd_T_Nil_usage___f221da5714a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:55.98805+00:00
-- url     : https://prove2.me/theorems/23e314da-16fa-599a-acdb-e49b5402c82d
-- title:
--   P2 M Positivity Theory Rg Ud T Nil usage   f221da5714a6: P2 M Positivity Theory Rg Ud T Nil usage   f221da5714a6
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil usage   f221da5714a6 construction uses the P2 M Positivity Theory Rg Ud T Nil usage   f221da5714a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/BasePPf.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/BasePPf.lean#L14-L27

import Definitions.hex_13.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_MainE
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_20.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_BasePPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.BasePf
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_T_Nil_usage___f221da5714a6 [CharZero k] : BaseP (k := k) := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«usage₁₀» := P2M_PositivityTheory_RgUd_T_Nil_usage___f221da5714a6
