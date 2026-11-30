-- Prove2me | Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
-- name    : GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:40.234642+00:00
-- url     : https://prove2.me/theorems/47cb1119-8799-58c7-a34e-36d20b0edf22
-- title:
--   Reduction: gl Norm One Splitting symm apply
-- statement:
--   The Reduction construction uses the gl Norm One Splitting symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionSplitting.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionSplitting.lean#L114-L116

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_36.hex_b2.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_GLnPowerSubgroups
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix MeasureTheory
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply (hn : 0 < n) (p : normOneGL K n × {r : ℝ // 0 < r}) :
    (glNormOneSplitting (K := K) hn).symm p = (p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2 := by sorry

attribute [defeq] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
