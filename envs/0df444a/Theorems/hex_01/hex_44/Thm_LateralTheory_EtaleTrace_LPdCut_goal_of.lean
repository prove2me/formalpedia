-- Prove2me | Theorems.hex_01.hex_44.Thm_LateralTheory_EtaleTrace_LPdCut_goal_of
-- name    : LateralTheory.EtaleTrace.LPdCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:48.693376+00:00
-- url     : https://prove2.me/theorems/0144f825-8c41-50be-acca-de5ff29f6c17
-- title:
--   LPd Cut: goal of
-- statement:
--   The LPd Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LPdCut.lean#L70-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LPdCut.lean#L70-L110

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_55.hex_9e.Thm_LateralTheory_E_LeafKumCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LPdCut

theorem LateralTheory.EtaleTrace.LPdCut.goal_of (hP : LProper) (hS : LSmooth) (hI : LIntegral) (hM : LMove) (hJ : LProjn) (hA : AffineLineTwistInvariance) (hE : LEmpty)
    (hL : LLoc) (hLim : LLim) (hB : LateralTheory.KummerTheory.Bock) (hT : LateralTheory.E.LeafTwistPf.LeafTwSec) : LPd := by sorry
