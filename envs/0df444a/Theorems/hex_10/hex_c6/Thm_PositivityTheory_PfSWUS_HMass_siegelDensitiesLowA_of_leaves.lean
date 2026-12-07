-- Prove2me | Theorems.hex_10.hex_c6.Thm_PositivityTheory_PfSWUS_HMass_siegelDensitiesLowA_of_leaves
-- name    : PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_leaves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:26.430432+00:00
-- url     : https://prove2.me/theorems/10c63d07-04ca-54a1-a6f1-812a41d4c4f2
-- title:
--   HMass: siegel Densities Low A of leaves
-- statement:
--   The HMass construction uses the siegel Densities Low A of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/MassTop.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/MassTop.lean#L7-L8

import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
import Definitions.hex_f0.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_MassTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass

theorem PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_leaves (hE1 : OneVecBinary) (hB : SchwartzDensInf) : SiegelDensitiesLowA := by sorry
