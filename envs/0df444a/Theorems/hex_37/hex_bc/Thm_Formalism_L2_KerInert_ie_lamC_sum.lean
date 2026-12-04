-- Prove2me | Theorems.hex_37.hex_bc.Thm_Formalism_L2_KerInert_ie_lamC_sum
-- name    : Formalism.L2.KerInert.ie_lamC_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:39:54.415504+00:00
-- url     : https://prove2.me/theorems/37bc3272-9aec-5c3a-89a3-ef280ce93849
-- title:
--   Ker Inert: ie lam C sum
-- statement:
--   The Ker Inert construction uses the ie lam C sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L83-L90

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.ie_lamC_sum (lam : Qbar →+* ℂ_[p]) {m : ℕ} (f : Fin m → ℂ) (h : ∀ k, f k ∈ Qbar) :
    lamC lam (∑ k, f k) = ∑ k, lamC lam (f k) := by sorry
