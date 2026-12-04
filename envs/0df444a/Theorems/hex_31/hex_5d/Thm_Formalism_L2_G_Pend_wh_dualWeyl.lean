-- Prove2me | Theorems.hex_31.hex_5d.Thm_Formalism_L2_G_Pend_wh_dualWeyl
-- name    : Formalism.L2.G.Pend.wh_dualWeyl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:38.386403+00:00
-- url     : https://prove2.me/theorems/315d21f4-d974-5000-959f-eeb1a0cc0ce2
-- title:
--   Pend: wh dual Weyl
-- statement:
--   The Pend construction uses the wh dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L855-L864
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L855-L864

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.wh_dualWeyl {K : Type*} [CommRing K] (r n : ℕ) (ν : Fin n → ℕ) (c : ℕ) {F : MvPolynomial (Fin r × Fin n) K}
    (hF : F ∈ dualWeyl K r n ν) : IsWeightedHomogeneous (fun _ : Fin r × Fin n => c) F (c * ∑ t, ν t) := by sorry
