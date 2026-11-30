-- Prove2me | Theorems.hex_39.hex_c1.Thm_GroundTheory_GroupCoh_tateAcyclic_of_shortExact_of_comp_eq_nsmul
-- name    : GroundTheory.GroupCoh.tateAcyclic_of_shortExact_of_comp_eq_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:15:58.574039+00:00
-- url     : https://prove2.me/theorems/39c1696e-acf1-42c3-81e9-f3af3cf05d80
-- title:
--   Group Coh: tate Acyclic of short Exact of comp eq nsmul
-- statement:
--   The Group Coh construction uses the tate Acyclic of short Exact of comp eq nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivialPGroup.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivialPGroup.lean#L49-L65

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]

theorem GroundTheory.GroupCoh.tateAcyclic_of_shortExact_of_comp_eq_nsmul {H : Type} [Group H] [Fintype H]
    (hH : IsPGroup p H) {S : ShortComplex (Rep ℤ H)} (hS : S.ShortExact) (e : S.X₂ ≅ S.X₁)
    (hf : S.f ≫ e.hom = p • 𝟙 S.X₁) (h₃ : TateAcyclic S.X₃) : TateAcyclic S.X₁ := by sorry
