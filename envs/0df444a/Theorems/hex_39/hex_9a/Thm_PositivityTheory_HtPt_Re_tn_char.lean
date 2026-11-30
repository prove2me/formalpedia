-- Prove2me | Theorems.hex_39.hex_9a.Thm_PositivityTheory_HtPt_Re_tn_char
-- name    : PositivityTheory.HtPt.Re.tn_char
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:33.001059+00:00
-- url     : https://prove2.me/theorems/399a2921-09a8-435a-a985-e5fb9b1dd77b
-- title:
--   Re: tn char
-- statement:
--   The Re construction uses the tn char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L144-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L144-L179

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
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
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]

theorem PositivityTheory.HtPt.Re.tn_char {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (e : N₁ × N₂ ≃+ N)
    (hs : ∀ g ∈ AA.carrier, (fun x => g (e ((e.symm x).1, 0))) ∈ AA.carrier) :
    AA.carrier.map (LinearMap.funLeft R C (e : N₁ × N₂ → N)) =
      tn (AA.carrier.map (LinearMap.funLeft R C fun y : N₁ => e (y, 0)))
        (AA.carrier.map (LinearMap.funLeft R C fun y : N₂ => e (0, y))) := by sorry
