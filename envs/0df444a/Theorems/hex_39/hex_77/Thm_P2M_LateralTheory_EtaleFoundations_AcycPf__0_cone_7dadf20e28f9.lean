-- Prove2me | Theorems.hex_39.hex_77.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9
-- name    : P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:19.000081+00:00
-- url     : https://prove2.me/theorems/39772608-a59a-5a5c-bbed-117ceb7a34c5
-- title:
--   P2 M Lateral Theory Etale Foundations Acyc Pf  0 cone 7dadf20e28f9: P2 M Lateral Theory Etale Foundations Acyc Pf  0 cone 7dadf20e28f9
-- statement:
--   The P2 M Lateral Theory Etale Foundations Acyc Pf  0 cone 7dadf20e28f9 construction uses the P2 M Lateral Theory Etale Foundations Acyc Pf  0 cone 7dadf20e28f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L29-L32

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9 {p N : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) :
    SimplexCategory.δ 0 ≫ cone a = a := by sorry

alias «LateralTheory».«EtaleFoundations».«AcycPf».«δ0_cone» := P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9
