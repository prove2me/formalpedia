-- Prove2me | Theorems.hex_47.hex_80.Thm_Formalism_L2_KerInert_oneCopyTh1S_of_isom
-- name    : Formalism.L2.KerInert.oneCopyTh1S_of_isom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:06:12.429276+00:00
-- url     : https://prove2.me/theorems/47800cb6-d61d-5e02-b494-beb48da28253
-- title:
--   Ker Inert: one Copy Th1 S of isom
-- statement:
--   The Ker Inert construction uses the one Copy Th1 S of isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/OneCopyTh1SOfIsom.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/OneCopyTh1SOfIsom.lean#L11-L12

import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Definitions.hex_9c.hex_8d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
import Definitions.hex_b0.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMCoord
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.KerInert.oneCopyTh1S_of_isom (hI : IsomONB) : OneCopyTh1S := by sorry
