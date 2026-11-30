-- Prove2me | Theorems.hex_3f.hex_d4.Thm_PositivityTheory_HtPt_Re_ret_af
-- name    : PositivityTheory.HtPt.Re.ret_af
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:42.890272+00:00
-- url     : https://prove2.me/theorems/3fd4e0bc-eeac-531c-9362-e32917706ec0
-- title:
--   Re: ret af
-- statement:
--   The Re construction uses the ret af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L229-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L229-L249

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re

theorem PositivityTheory.HtPt.Re.ret_af : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ (N₁ : Type) [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁], ∀ (N₂ : Type) [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂], ∀ (ι₁ : N₁ →+ N) (π₁ : N →+ N₁) (ι₂ : N₂ →+ N) (π₂ : N →+ N₂), (∀ y, π₁ (ι₁ y) = y) → (∀ y, π₂ (ι₂ y) = y) → (∀ x, ι₁ (π₁ x) + ι₂ (π₂ x) = x) → (∀ y, π₁ (ι₂ y) = 0) → (∀ y, π₂ (ι₁ y) = 0) → (∀ g ∈ AA.carrier, (fun x => g (ι₁ (π₁ x))) ∈ AA.carrier) → (∀ g ∈ AA.carrier, (fun x => g (ι₂ (π₂ x))) ∈ AA.carrier) → ∀ a b, HasLen v R (AFQuot p (AA.carrier.map (LinearMap.funLeft R C (ι₁ : N₁ → N)))) a → HasLen v R (AFQuot p (AA.carrier.map (LinearMap.funLeft R C (ι₂ : N₂ → N)))) b → HasLen v R (AFQuot p AA.carrier) (a * b) := by sorry
