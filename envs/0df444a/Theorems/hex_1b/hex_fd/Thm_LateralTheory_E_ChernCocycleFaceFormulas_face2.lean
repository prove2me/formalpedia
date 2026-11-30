-- Prove2me | Theorems.hex_1b.hex_fd.Thm_LateralTheory_E_ChernCocycleFaceFormulas_face2
-- name    : LateralTheory.E.ChernCocycleFaceFormulas.face2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:11.070267+00:00
-- url     : https://prove2.me/theorems/1bfd110c-df35-5eba-a7d7-411f0ffffcf9
-- title:
--   Chern Cocycle Face Formulas: face2
-- statement:
--   The Chern Cocycle Face Formulas construction uses the face2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L19-L20

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas

theorem LateralTheory.E.ChernCocycleFaceFormulas.face2 {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 2 = x.sub 0 1 (by omega) := by sorry
