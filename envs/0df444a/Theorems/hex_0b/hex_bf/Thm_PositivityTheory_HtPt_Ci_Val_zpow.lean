-- Prove2me | Theorems.hex_0b.hex_bf.Thm_PositivityTheory_HtPt_Ci_Val_zpow
-- name    : PositivityTheory.HtPt.Ci.Val.zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:19.811502+00:00
-- url     : https://prove2.me/theorems/0bbf5e9d-3a53-4084-a03c-ac81a7a68c29
-- title:
--   Val: zpow
-- statement:
--   The Val construction uses the zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/OfMem.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/OfMem.lean#L41-L45

import Mathlib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci PositivityTheory.HtPt.Ci.Val
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {R : Type} [CommRing R]
  [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}

theorem PositivityTheory.HtPt.Ci.Val.zpow {K : Type} [Field K] {z : Spec (CommRingCat.of K) ⟶ X} {a : Ω} {r : K} (ha : ValAt ξ z a r)
    (ha' : ValAt ξ z a⁻¹ r⁻¹) (n : ℤ) : ValAt ξ z (a ^ n) (r ^ n) := by sorry
