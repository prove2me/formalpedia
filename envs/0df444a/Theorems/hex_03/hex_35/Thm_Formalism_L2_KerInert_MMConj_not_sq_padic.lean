-- Prove2me | Theorems.hex_03.hex_35.Thm_Formalism_L2_KerInert_MMConj_not_sq_padic
-- name    : Formalism.L2.KerInert.MMConj.not_sq_padic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:14.205294+00:00
-- url     : https://prove2.me/theorems/0335c828-b3af-566f-a2c3-a812c521b5bf
-- title:
--   MMConj: not sq padic
-- statement:
--   The MMConj construction uses the not sq padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L11-L42

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.KerInert.MMConj

theorem Formalism.L2.KerInert.MMConj.not_sq_padic (d p : ℕ) [Fact p.Prime] (hj : jacobiSym (-(d : ℤ)) p = -1) (y : ℚ_[p]) :
    y ^ 2 ≠ -(d : ℚ_[p]) := by sorry
