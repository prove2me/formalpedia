-- Prove2me | Theorems.hex_43.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classFinAt_zero
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classFinAt_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:25.336585+00:00
-- url     : https://prove2.me/theorems/4379f0dc-f8b8-5295-9d74-663f9ae3ee27
-- title:
--   Genus Mass Volumes: class Fin At zero
-- statement:
--   The Genus Mass Volumes construction uses the class Fin At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassZero.lean#L75-L78

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classFinAt_zero (D : D7) : ClassFinAt D 0 := by sorry
