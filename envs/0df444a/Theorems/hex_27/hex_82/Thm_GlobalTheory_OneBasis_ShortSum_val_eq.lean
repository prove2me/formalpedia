-- Prove2me | Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
-- name    : GlobalTheory.OneBasis.ShortSum.val_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:22:48.760312+00:00
-- url     : https://prove2.me/theorems/2782fc0b-6164-479d-8873-9f33a1285f38
-- title:
--   Short Sum: val eq
-- statement:
--   The Short Sum construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ShortestRepresentativesFormSumDependsOnLattice.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ShortestRepresentativesFormSumDependsOnLattice.lean#L50-L58

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.ShortSum
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.OneBasis.ShortSum.val_eq {k r r' mu mu' : ℕ} {Q : X → ℤ} {cls : Fin r → X} {cls' : Fin r' → X} (h : Adapted k Q cls mu)
    (h' : Adapted k Q cls' mu') {i : Fin r} {i' : Fin r'}
    (e : (QuotientAddGroup.mk (cls i) : X ⧸ mulSub X k) = QuotientAddGroup.mk (cls' i')) :
    Q (cls i) = Q (cls' i') := by sorry
