-- Prove2me | Theorems.hex_26.hex_9a.Thm_LateralTheory_E_LiftPf_mem_of_comp
-- name    : LateralTheory.E.LiftPf.mem_of_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:32.863706+00:00
-- url     : https://prove2.me/theorems/269afa78-557d-5138-bf1b-cd21fe7d5f86
-- title:
--   Lift Pf: mem of comp
-- statement:
--   The Lift Pf construction uses the mem of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L72-L84

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_ae.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.LiftPf
variable {B : Type} [CommRing B]

theorem LateralTheory.E.LiftPf.mem_of_comp (I : Ideal B) (Q : PartDiagCut.Part (B ⧸ I)) (z : PiLocalization₂ I Q)
    (hz : ∀ g : Q.1, ∃ w ∈ I.map (βP I Q), ∃ c : Localization (S I g.1), z g = c * w g) :
    z ∈ I.map (βP I Q) := by sorry
