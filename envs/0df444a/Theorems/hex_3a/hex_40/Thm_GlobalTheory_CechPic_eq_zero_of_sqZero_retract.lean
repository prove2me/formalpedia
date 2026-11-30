-- Prove2me | Theorems.hex_3a.hex_40.Thm_GlobalTheory_CechPic_eq_zero_of_sqZero_retract
-- name    : GlobalTheory.CechPic.eq_zero_of_sqZero_retract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:52.156152+00:00
-- url     : https://prove2.me/theorems/3a407bab-3e13-4003-bb5e-fc0197fc177f
-- title:
--   Cech Pic: eq zero of sq Zero retract
-- statement:
--   The Cech Pic construction uses the eq zero of sq Zero retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardClassEqZeroOfSquareZeroRetraction.lean#L33-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardClassEqZeroOfSquareZeroRetraction.lean#L33-L143

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassEqZeroOfSquareZeroRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory.SmallExtLift

theorem GlobalTheory.CechPic.eq_zero_of_sqZero_retract : ∀ {X X' : Scheme.{0}} (i : X ⟶ X') (q : X' ⟶ X), i ≫ q = 𝟙 X → (∀ x, i (q x) = x) → IsUnit (2 : Γ(X', ⊤)) → (∀ (W : X'.Opens) (f g : Γ(X', W)), (i.app W).hom f = 0 → (i.app W).hom g = 0 → f * g = 0) → ∀ (c : GlobalTheory.CechPic.Pic X'), GlobalTheory.CechPic.pull i c = 0 → 2 • c = 0 → c = 0 := by sorry
