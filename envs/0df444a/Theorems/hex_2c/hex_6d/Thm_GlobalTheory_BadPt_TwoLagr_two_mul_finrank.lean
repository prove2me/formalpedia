-- Prove2me | Theorems.hex_2c.hex_6d.Thm_GlobalTheory_BadPt_TwoLagr_two_mul_finrank
-- name    : GlobalTheory.BadPt.TwoLagr.two_mul_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:34:14.313241+00:00
-- url     : https://prove2.me/theorems/2c6d3ea4-1381-5366-ab40-39fbe63c400f
-- title:
--   Two Lagr: two mul finrank
-- statement:
--   The Two Lagr construction uses the two mul finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L19-L34

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}

theorem GlobalTheory.BadPt.TwoLagr.two_mul_finrank (hβ : Function.Injective β) (hs : ∀ s w, β s w = - β w s) {F : Submodule K H}
    (hF : IsLagr β F) : finrank K F + finrank K F = finrank K H := by sorry
