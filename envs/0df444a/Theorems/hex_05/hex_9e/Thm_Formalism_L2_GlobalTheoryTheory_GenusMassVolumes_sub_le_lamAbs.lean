-- Prove2me | Theorems.hex_05.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_sub_le_lamAbs
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.sub_le_lamAbs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:25:10.123289+00:00
-- url     : https://prove2.me/theorems/059ec4ad-6481-519b-b2bc-69830c4fa528
-- title:
--   Genus Mass Volumes: sub le lam Abs
-- statement:
--   The Genus Mass Volumes construction uses the sub le lam Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L73-L74

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.sub_le_lamAbs {N : ℕ} (lam : Fin N → ℝ) (a b : Fin N) : lam a - lam b ≤ lamAbs lam := by sorry
