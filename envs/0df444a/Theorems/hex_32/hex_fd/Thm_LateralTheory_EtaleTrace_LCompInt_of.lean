-- Prove2me | Theorems.hex_32.hex_fd.Thm_LateralTheory_EtaleTrace_LCompInt_of
-- name    : LateralTheory.EtaleTrace.LCompInt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:25.824357+00:00
-- url     : https://prove2.me/theorems/32fdf928-6e5f-5b68-ba7a-8b647a22066e
-- title:
--   Etale Trace: LComp Int of
-- statement:
--   The Etale Trace construction uses the LComp Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCompIntPf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCompIntPf.lean#L9-L13

import Definitions.hex_6b.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_LCompDecPf
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_1c.hex_16.Def_Development_EtaleCohomology_EtaleTrace_LCompIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.LCompInt_of : LCompInt := by sorry
