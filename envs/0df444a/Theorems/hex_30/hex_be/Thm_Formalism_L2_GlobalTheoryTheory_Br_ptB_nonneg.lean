-- Prove2me | Theorems.hex_30.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_Br_ptB_nonneg
-- name    : Formalism.L2.GlobalTheoryTheory.Br.ptB_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:33:02.758575+00:00
-- url     : https://prove2.me/theorems/30be736f-e3ba-5e8f-b3ca-7d5fb4e20d17
-- title:
--   Br: pt B nonneg
-- statement:
--   The Br construction uses the pt B nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClassesFrames.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfClassesFrames.lean#L52-L53

import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8b.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClassesFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField

theorem Formalism.L2.GlobalTheoryTheory.Br.ptB_nonneg (D : D7) (u : D.what₂.Word) : 0 ≤ ptB D u := by sorry
