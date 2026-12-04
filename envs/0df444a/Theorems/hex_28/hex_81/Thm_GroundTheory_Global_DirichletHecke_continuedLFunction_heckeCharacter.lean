-- Prove2me | Theorems.hex_28.hex_81.Thm_GroundTheory_Global_DirichletHecke_continuedLFunction_heckeCharacter
-- name    : GroundTheory.Global.DirichletHecke.continuedLFunction_heckeCharacter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:30.934301+00:00
-- url     : https://prove2.me/theorems/288167e8-7480-5037-94c4-79b79d744a1e
-- title:
--   Dirichlet Hecke: continued LFunction hecke Character
-- statement:
--   The Dirichlet Hecke construction uses the continued LFunction hecke Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L101-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L101-L160

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.continuedLFunction_heckeCharacter (hχ : χ.IsPrimitive) {s : ℂ} (hs : s ≠ 1 ∨ χ ≠ 1) :
    (heckeCharacter χ).continuedLFunction s = DirichletCharacter.LFunction χ s := by sorry
