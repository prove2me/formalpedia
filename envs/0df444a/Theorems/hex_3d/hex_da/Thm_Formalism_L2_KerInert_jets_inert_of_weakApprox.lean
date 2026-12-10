-- Prove2me | Theorems.hex_3d.hex_da.Thm_Formalism_L2_KerInert_jets_inert_of_weakApprox
-- name    : Formalism.L2.KerInert.jets_inert_of_weakApprox
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:49:07.100716+00:00
-- url     : https://prove2.me/theorems/3dda4cac-a178-5125-9e4c-e99423c69494
-- title:
--   Ker Inert: jets inert of weak Approx
-- statement:
--   The Ker Inert construction uses the jets inert of weak Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/IntegralInertOfWeakApprox.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/IntegralInertOfWeakApprox.lean#L16-L17

import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Definitions.hex_a0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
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

theorem Formalism.L2.KerInert.jets_inert_of_weakApprox (h : WeakApproxAndOrthonormalBases) (hJ : PhiJetInt) : JetsInert := by sorry
