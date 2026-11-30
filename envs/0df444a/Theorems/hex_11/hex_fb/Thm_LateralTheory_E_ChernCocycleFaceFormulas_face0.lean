-- Prove2me | Theorems.hex_11.hex_fb.Thm_LateralTheory_E_ChernCocycleFaceFormulas_face0
-- name    : LateralTheory.E.ChernCocycleFaceFormulas.face0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:11.634416+00:00
-- url     : https://prove2.me/theorems/11fb2bb6-3157-5cce-bd93-d1b3444a5b72
-- title:
--   Chern Cocycle Face Formulas: face0
-- statement:
--   The Chern Cocycle Face Formulas construction uses the face0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L16-L17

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

theorem LateralTheory.E.ChernCocycleFaceFormulas.face0 {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 0 = x.sub 1 1 (by omega) := by sorry
