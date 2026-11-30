-- Prove2me | Theorems.hex_46.hex_c9.Thm_GlobalTheory_DescentLocal_cmpY_fst
-- name    : GlobalTheory.DescentLocal.cmpY_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:42.922999+00:00
-- url     : https://prove2.me/theorems/46c9aa40-b316-5b1f-bbab-43b7b6851a30
-- title:
--   Descent Local: cmp Y fst
-- statement:
--   The Descent Local construction uses the cmp Y fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L65-L67

import Mathlib
import Definitions.hex_7b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BcDatumNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.DescentLocal
variable {X U Y X₁ X₂ X₃ : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X}
  {j₃ : X₃ ⟶ X}

theorem GlobalTheory.DescentLocal.cmpY_fst (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    cmpY u p k hk ≫ pullback.fst p (pullback.fst u j₂) = pullback.fst p (pullback.fst u j₁) := by sorry
