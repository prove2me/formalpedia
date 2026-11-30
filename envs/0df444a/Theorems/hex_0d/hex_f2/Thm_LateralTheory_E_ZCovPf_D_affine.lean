-- Prove2me | Theorems.hex_0d.hex_f2.Thm_LateralTheory_E_ZCovPf_D_affine
-- name    : LateralTheory.E.ZCovPf.D_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:54.457424+00:00
-- url     : https://prove2.me/theorems/0df2374d-4d42-5e08-99fc-72a1ded60884
-- title:
--   ZCov Pf: D affine
-- statement:
--   The ZCov Pf construction uses the D affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L43-L45

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
open LateralTheory LateralTheory.E LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.ZCovPf.D_affine (i : Fin 2) : IsAffineOpen (D i) := by sorry
