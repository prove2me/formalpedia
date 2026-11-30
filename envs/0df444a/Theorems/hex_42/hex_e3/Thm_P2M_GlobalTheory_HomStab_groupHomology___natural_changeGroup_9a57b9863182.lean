-- Prove2me | Theorems.hex_42.hex_e3.Thm_P2M_GlobalTheory_HomStab_groupHomology___natural_changeGroup_9a57b9863182
-- name    : P2M_GlobalTheory_HomStab_groupHomology___natural_changeGroup_9a57b9863182
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:36.395587+00:00
-- url     : https://prove2.me/theorems/42e37224-e29b-5450-9fd4-b400f89384ac
-- title:
--   P2 M Global Theory Hom Stab group Homology   natural change Group 9a57b9863182: P2 M Global Theory Hom Stab group Homology   natural change Group 9a57b9863182
-- statement:
--   The P2 M Global Theory Hom Stab group Homology   natural change Group 9a57b9863182 construction uses the P2 M Global Theory Hom Stab group Homology   natural change Group 9a57b9863182 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyLongExactMapsNaturalOfRes.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyLongExactMapsNaturalOfRes.lean#L20-L36

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_35.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyLongExactMapsNaturalOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab

theorem P2M_GlobalTheory_HomStab_groupHomology___natural_changeGroup_9a57b9863182 : ∀ (k G H : Type) [CommRing k] [Group G] [Group H] (φ : H →* G) (X : ShortComplex (Rep k H)) (Y : ShortComplex (Rep k G)) (hX : X.ShortExact) (hY : Y.ShortExact) (u₁ : X.X₁ ⟶ Rep.res φ Y.X₁) (u₂ : X.X₂ ⟶ Rep.res φ Y.X₂) (u₃ : X.X₃ ⟶ Rep.res φ Y.X₃), (∀ a, u₂.hom (X.f.hom a) = Y.f.hom (u₁.hom a)) → (∀ a, u₃.hom (X.g.hom a) = Y.g.hom (u₂.hom a)) → ∀ n : ℕ, groupHomology.δ hX (n + 1) n rfl ≫ groupHomology.map φ u₁ n = groupHomology.map φ u₃ (n + 1) ≫ groupHomology.δ hY (n + 1) n rfl ∧ hMap X.f n ≫ groupHomology.map φ u₂ n = groupHomology.map φ u₁ n ≫ hMap Y.f n ∧ hMap X.g n ≫ groupHomology.map φ u₃ n = groupHomology.map φ u₂ n ≫ hMap Y.g n := by sorry

alias «GlobalTheory».«HomStab».«groupHomology_δ_natural_changeGroup» := P2M_GlobalTheory_HomStab_groupHomology___natural_changeGroup_9a57b9863182
