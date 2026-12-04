-- Prove2me | Theorems.hex_0d.hex_25.Thm_Formalism_L2_KerInert_RepFrame_sum4
-- name    : Formalism.L2.KerInert.RepFrame.sum4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:31.894268+00:00
-- url     : https://prove2.me/theorems/0d259d3b-cf16-546a-a1d8-e815d1c7b9f7
-- title:
--   Rep Frame: sum4
-- statement:
--   The Rep Frame construction uses the sum4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L113-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L113-L134

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul
import Theorems.hex_50.hex_f8.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_sum4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
variable {S : Type} [CommSemiring S] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Formalism.L2.KerInert.RepFrame.sum4 (A : α → S) (B : β → S) (P : α → γ → S) (Q : β → δ → S) (z : γ → δ → S) :
    ∑ b, ∑ a, A a * B b * ∑ c, ∑ d, P a c * Q b d * z c d =
      ∑ c, ∑ d, (∑ a, A a * P a c) * (∑ b, Q b d * B b) * z c d := by sorry
