-- Prove2me | solution 1 for CompanionTheory.D.LK.discrete_series_unique_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:13.933147+00:00
-- url     : https://prove2.me/submissions/fb6143ee-3191-446f-9aed-feafb56323bf

import Definitions.hex_01.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsDerivedOnOfIsKMod
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_1f.hex_98.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_UniqHpkOf
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_86.hex_f6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_TopUniq
import Theorems.hex_09.hex_30.Thm_CompanionTheory_D_LK_hKModExists
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_94.hex_94.Thm_CompanionTheory_D_LK_hOrthCyc
import Theorems.hex_41.hex_5f.Thm_GlobalTheory_CompanionTheory_DSUniq_ds_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.LK
namespace CompanionTheory.D.LK
theorem _root_.solution : DSUniqP := GlobalTheory.CompanionTheory.DSUniq.ds_unique hMultAlg hKModExists hOrthCyc
end CompanionTheory.D.LK
