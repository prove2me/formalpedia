-- Prove2me | Theorems.hex_1b.hex_03.Thm_Formalism_L2_KerInert_AlgTP_mem_one_iff
-- name    : Formalism.L2.KerInert.AlgTP.mem_one_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:56:34.441103+00:00
-- url     : https://prove2.me/theorems/1b03473c-ed2e-5562-84ff-79963cf55202
-- title:
--   Alg TP: mem one iff
-- statement:
--   The Alg TP construction uses the mem one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgebraicTranslatesAllData.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgebraicTranslatesAllData.lean#L38-L41

import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Definitions.hex_d3.hex_27.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgebraicTranslatesAllData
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
open Formalism.L2.KerInert.AlgTP
open NumberField Formalism.BasicNotions Formalism.L2.Ker

theorem Formalism.L2.KerInert.AlgTP.mem_one_iff {E : Type} [Field E] [NumberField E] (w : E) :
    w ∈ (1 : Submodule (𝓞 E) E) ↔ IsIntegral ℤ w := by sorry
