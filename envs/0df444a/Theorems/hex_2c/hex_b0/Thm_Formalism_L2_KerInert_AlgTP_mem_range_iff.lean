-- Prove2me | Theorems.hex_2c.hex_b0.Thm_Formalism_L2_KerInert_AlgTP_mem_range_iff
-- name    : Formalism.L2.KerInert.AlgTP.mem_range_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:56:36.468349+00:00
-- url     : https://prove2.me/theorems/2cb076e4-5a13-5db1-b78e-4cef9aee85e1
-- title:
--   Alg TP: mem range iff
-- statement:
--   The Alg TP construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgebraicTranslatesAllData.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgebraicTranslatesAllData.lean#L43-L46

import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Definitions.hex_d3.hex_27.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgebraicTranslatesAllData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.KerInert.AlgTP.mem_range_iff {E : Type} [Field E] [NumberField E] (w : E) :
    w ∈ (algebraMap (𝓞 E) E).range ↔ IsIntegral ℤ w := by sorry
