-- Prove2me | Theorems.hex_17.hex_65.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___apply_db07d4b535cc
-- name    : P2M_GroundTheory_Arith_SchemeCoh_H___apply_db07d4b535cc
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:33:16.006299+00:00
-- url     : https://prove2.me/theorems/1765599e-e6ce-4580-8ad1-a5ca3b0ec36b
-- title:
--   P2 M Ground Theory Arith Scheme Coh H   apply db07d4b535cc: P2 M Ground Theory Arith Scheme Coh H   apply db07d4b535cc
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh H   apply db07d4b535cc construction uses the P2 M Ground Theory Arith Scheme Coh H   apply db07d4b535cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/SheafH.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/SheafH.lean#L166-L167

import Mathlib
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Limits Opposite Abelian
universe w' v u
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)

theorem P2M_GroundTheory_Arith_SchemeCoh_H___apply_db07d4b535cc (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : Sheaf.H S.X₃ n₀) :
    H.δ hS n₀ n₁ h x = x.comp hS.extClass h := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«H».«δ_apply» := P2M_GroundTheory_Arith_SchemeCoh_H___apply_db07d4b535cc
