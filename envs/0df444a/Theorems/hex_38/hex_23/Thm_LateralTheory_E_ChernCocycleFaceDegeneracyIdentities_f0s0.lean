-- Prove2me | Theorems.hex_38.hex_23.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f0s0
-- name    : LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f0s0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:48.885349+00:00
-- url     : https://prove2.me/theorems/38234155-fa22-53d3-a163-3e184d838c81
-- title:
--   Chern Cocycle Face Degeneracy Identities: f0s0
-- statement:
--   The Chern Cocycle Face Degeneracy Identities construction uses the f0s0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L16-L18

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceDegeneracyIdentities

theorem LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f0s0 {E : Spc} {U : Scheme.{0}} (x : Sx E 3 U) : (x.face 0).sub 0 1 (by omega) = x.sub 1 1 (by omega) := by sorry
