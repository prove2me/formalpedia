-- Prove2me | Theorems.hex_3c.hex_ae.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_second_face_succ_alternating_sum
-- name    : LateralTheory.EtaleFoundations.AcycPf.simplex_pair_second_face_succ_alternating_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:18.917725+00:00
-- url     : https://prove2.me/theorems/3cae3e7f-1a50-5b62-a76d-104e25cd9f3c
-- title:
--   Acyc Pf: simplex pair second face succ alternating sum
-- statement:
--   The Acyc Pf construction uses the simplex pair second face succ alternating sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L82-L84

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

theorem LateralTheory.EtaleFoundations.AcycPf.simplex_pair_second_face_succ_alternating_sum {N p r : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, r + 1, a, b⟩ : Pr N) = ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • X p r a (SimplexCategory.δ i ≫ b) := by sorry
