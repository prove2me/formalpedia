-- Prove2me | Theorems.hex_2a.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_facProd_mul_le
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.facProd_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:12:29.724847+00:00
-- url     : https://prove2.me/theorems/2a19c8aa-43af-5fa7-bca9-1a0a1a65e595
-- title:
--   Genus Mass Volumes: fac Prod mul le
-- statement:
--   The Genus Mass Volumes construction uses the fac Prod mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L76-L82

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.facProd_mul_le (p q : ℕ) : facProd p * facProd q ≤ facProd (p + q) := by sorry
