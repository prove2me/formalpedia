-- Prove2me | Theorems.hex_28.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_landherrSmall_of_hasse
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.landherrSmall_of_hasse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:11.931392+00:00
-- url     : https://prove2.me/theorems/2824ecc8-828f-5fb1-ac76-cd3d543e25dc
-- title:
--   Genus Mass Volumes: landherr Small of hasse
-- statement:
--   The Genus Mass Volumes construction uses the landherr Small of hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremTwoFamilyOfVolume.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremTwoFamilyOfVolume.lean#L25-L29

import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.landherrSmall_of_hasse (D : D7) (h : LandherrHasse D) : LandherrSmall D := by sorry
