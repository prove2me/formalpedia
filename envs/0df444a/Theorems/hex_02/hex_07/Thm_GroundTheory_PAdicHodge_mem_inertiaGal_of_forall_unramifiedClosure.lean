-- Prove2me | Theorems.hex_02.hex_07.Thm_GroundTheory_PAdicHodge_mem_inertiaGal_of_forall_unramifiedClosure
-- name    : GroundTheory.PAdicHodge.mem_inertiaGal_of_forall_unramifiedClosure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:09:48.214783+00:00
-- url     : https://prove2.me/theorems/020764da-6dcd-5b43-a17e-933933415f9e
-- title:
--   PAdic Hodge: mem inertia Gal of forall unramified Closure
-- statement:
--   The PAdic Hodge construction uses the mem inertia Gal of forall unramified Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularSenTate.lean#L14-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularSenTate.lean#L14-L61

import Mathlib
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Module
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.mem_inertiaGal_of_forall_unramifiedClosure {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {σ : Gal(PadicAlgCl p/K)} (hσ : ∀ u ∈ unramifiedClosure p, σ u = u) : σ ∈ inertiaGal K := by sorry
