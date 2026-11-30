-- Prove2me | Theorems.hex_03.hex_95.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_cone_succ_formula
-- name    : LateralTheory.EtaleFoundations.AcycPf.simplex_pair_first_face_cone_succ_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:12.558293+00:00
-- url     : https://prove2.me/theorems/0395dc5c-cfd1-5b9b-93a7-4aba225a56f1
-- title:
--   Acyc Pf: simplex pair first face cone succ formula
-- statement:
--   The Acyc Pf construction uses the simplex pair first face cone succ formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L92-L96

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

theorem LateralTheory.EtaleFoundations.AcycPf.simplex_pair_first_face_cone_succ_formula {N p r : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨p + 2, r, cone a, b⟩ : Pr N) = X (p + 1) r a b - ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • X (p + 1) r (cone (SimplexCategory.δ i ≫ a)) b := by sorry
