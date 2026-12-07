-- Prove2me | Theorems.hex_33.hex_c4.Thm_GlobalTheory_T_cechNonvanishing_lineBundleInvMix_one_zero
-- name    : GlobalTheory.T.cechNonvanishing_lineBundleInvMix_one_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:29:50.07434+00:00
-- url     : https://prove2.me/theorems/33c40b1a-1c49-510a-a2a5-45312a82f92f
-- title:
--   T: cech Nonvanishing line Bundle Inv Mix one zero
-- statement:
--   The T construction uses the cech Nonvanishing line Bundle Inv Mix one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNonvanishingLineBundleInvMixOneZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNonvanishingLineBundleInvMixOneZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNonvanishingLineBundleInvMixOneZero
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Tri
import Definitions.hex_f5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNonvanishingLineBundleInvMixOneZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cechNonvanishing_lineBundleInvMix_one_zero : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (L : LB A.left), L.IsLB → ∀ j : ℕ, NV A L j → NV A (mix A L 1 0) j := by sorry
