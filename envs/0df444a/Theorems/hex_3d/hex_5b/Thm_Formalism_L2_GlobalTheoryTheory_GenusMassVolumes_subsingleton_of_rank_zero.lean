-- Prove2me | Theorems.hex_3d.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_subsingleton_of_rank_zero
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.subsingleton_of_rank_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:10:20.22439+00:00
-- url     : https://prove2.me/theorems/3d5b6da3-4ea3-5e46-8242-23af9562da1b
-- title:
--   Genus Mass Volumes: subsingleton of rank zero
-- statement:
--   The Genus Mass Volumes construction uses the subsingleton of rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L53-L56

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.subsingleton_of_rank_zero {E : Type} [Field E] [NumberField E] [StarRing E] (W : HSpace E)
    (hrk : W.rank = 0) : Subsingleton W.V := by sorry
