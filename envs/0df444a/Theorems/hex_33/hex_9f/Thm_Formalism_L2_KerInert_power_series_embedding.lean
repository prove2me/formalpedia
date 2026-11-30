-- Prove2me | Theorems.hex_33.hex_9f.Thm_Formalism_L2_KerInert_power_series_embedding
-- name    : Formalism.L2.KerInert.power_series_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:44.393149+00:00
-- url     : https://prove2.me/theorems/339fc96d-9e0d-5145-ac6f-450912d7dadc
-- title:
--   Ker Inert: power series embedding
-- statement:
--   The Ker Inert construction uses the power series embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PowerSeriesEmbedding.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/PowerSeriesEmbedding.lean#L30-L35

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_df.hex_16.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlaceB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions

theorem Formalism.L2.KerInert.power_series_embedding : PSerIota := by sorry
