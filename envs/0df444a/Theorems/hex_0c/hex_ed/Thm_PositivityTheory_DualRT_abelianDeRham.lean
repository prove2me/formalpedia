-- Prove2me | Theorems.hex_0c.hex_ed.Thm_PositivityTheory_DualRT_abelianDeRham
-- name    : PositivityTheory.DualRT.abelianDeRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:28.592571+00:00
-- url     : https://prove2.me/theorems/0ceda6e5-4523-5f1b-860a-f1063d954571
-- title:
--   Dual RT: abelian De Rham
-- statement:
--   The Dual RT construction uses the abelian De Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DualAbelianScheme/AbelianDeRhamDuality/AbelianDeRhamDuality.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DualAbelianScheme/AbelianDeRhamDuality/AbelianDeRhamDuality.lean#L20-L23

import Mathlib
import Definitions.hex_6f.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_SurjAllOfHodge
import Definitions.hex_67.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_88.hex_5e.Def_Development_WeilBound_CoreStatements_AbelianDeRhamStructure_AbelianDeRhamPages_AbelianDeRhamStructureOfPage
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_12.hex_e5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_AbelianDeRhamDuality
import Theorems.hex_0e.hex_cd.Thm_CrystallinePoints_Pd_abelianDeRham

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open PositivityTheory PositivityTheory.DualRT
open GlobalTheory.Published

theorem PositivityTheory.DualRT.abelianDeRham : AbelianDeRham := by sorry
