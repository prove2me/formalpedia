-- Prove2me | Theorems.hex_2d.hex_b4.Thm_P2M_LateralTheory_CohomologicalPurity_ZlocPf_mem__64a9005edc15
-- name    : P2M_LateralTheory_CohomologicalPurity_ZlocPf_mem__64a9005edc15
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:44.025995+00:00
-- url     : https://prove2.me/theorems/2db4915e-673c-5163-82a5-f1a60e818989
-- title:
--   P2 M Lateral Theory Cohomological Purity Zloc Pf mem  64a9005edc15: P2 M Lateral Theory Cohomological Purity Zloc Pf mem  64a9005edc15
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Zloc Pf mem  64a9005edc15 construction uses the P2 M Lateral Theory Cohomological Purity Zloc Pf mem  64a9005edc15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZlocPf.lean#L57-L59

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf

theorem P2M_LateralTheory_CohomologicalPurity_ZlocPf_mem__64a9005edc15 {X : Scheme.{0}} (V : X.Opens) (q : V.toScheme) : V.ι q ∈ V := by sorry

alias «LateralTheory».«CohomologicalPurity».«ZlocPf».«memι» := P2M_LateralTheory_CohomologicalPurity_ZlocPf_mem__64a9005edc15
