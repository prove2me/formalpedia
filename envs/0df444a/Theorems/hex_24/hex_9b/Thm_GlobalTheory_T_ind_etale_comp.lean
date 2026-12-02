-- Prove2me | Theorems.hex_24.hex_9b.Thm_GlobalTheory_T_ind_etale_comp
-- name    : GlobalTheory.T.ind_etale_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:44.423554+00:00
-- url     : https://prove2.me/theorems/249b4830-30c8-5f46-8bfd-960e8ab98a96
-- title:
--   T: ind etale comp
-- statement:
--   The T construction uses the ind etale comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IndEtaleComp.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IndEtaleComp.lean#L11-L12

import Mathlib
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GroupActionHaarScalingContinuous
import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_6e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtale
import Definitions.hex_57.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleTensorProductLeft
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IndEtaleComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ind_etale_comp : ∀ (X Y Z : Type) [CommRing X] [CommRing Y] [CommRing Z] (f : X →+* Y) (g : Y →+* Z), GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale f → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale g → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (g.comp f) := by sorry
