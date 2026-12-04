-- Prove2me | Theorems.hex_14.hex_d6.Thm_Formalism_L2_KerInert_MMFour_sum_eIdx
-- name    : Formalism.L2.KerInert.MMFour.sum_eIdx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:45.416942+00:00
-- url     : https://prove2.me/theorems/14d6511e-edf9-55a3-b86c-01a153a8fdba
-- title:
--   MMFour: sum e Idx
-- statement:
--   The MMFour construction uses the sum e Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L39-L41

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {n n' r : ℕ} {R : Type*} [CommRing R]

theorem Formalism.L2.KerInert.MMFour.sum_eIdx {M : Type*} [AddCommMonoid M] (F : Fin (n' * n * r) → M) :
    ∑ q, F q = ∑ P : Fin n' × Fin n, ∑ x : Fin r, F (eIdx n' n r (P, x)) := by sorry
