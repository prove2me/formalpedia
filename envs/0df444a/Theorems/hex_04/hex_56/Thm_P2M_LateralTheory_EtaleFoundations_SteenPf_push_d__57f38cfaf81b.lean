-- Prove2me | Theorems.hex_04.hex_56.Thm_P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__57f38cfaf81b
-- name    : P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__57f38cfaf81b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:40.430208+00:00
-- url     : https://prove2.me/theorems/04561097-2edc-5980-ab31-8b4574e16486
-- title:
--   P2 M Lateral Theory Etale Foundations Steen Pf push d  57f38cfaf81b: P2 M Lateral Theory Etale Foundations Steen Pf push d  57f38cfaf81b
-- statement:
--   The P2 M Lateral Theory Etale Foundations Steen Pf push d  57f38cfaf81b construction uses the P2 M Lateral Theory Etale Foundations Steen Pf push d  57f38cfaf81b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L7-L13

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_47.hex_ff.Def_Development_EtaleCohomology_TateTwists_SteenrodPrismChainDifferentialSquaredEqZeroOfEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf

theorem P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__57f38cfaf81b {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (z : Pr N) :
    Pr.push θ z.d₁ = Pr.d₁ (N := M) ⟨z.1, z.2.1, z.2.2.1 ≫ θ, z.2.2.2 ≫ θ⟩ := by sorry

alias «LateralTheory».«EtaleFoundations».«SteenPf».«push_d₁» := P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__57f38cfaf81b
