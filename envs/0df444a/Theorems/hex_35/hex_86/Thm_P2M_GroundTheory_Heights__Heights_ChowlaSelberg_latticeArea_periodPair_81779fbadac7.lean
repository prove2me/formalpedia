-- Prove2me | Theorems.hex_35.hex_86.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_periodPair_81779fbadac7
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_periodPair_81779fbadac7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:19.310482+00:00
-- url     : https://prove2.me/theorems/3586c89d-c326-55e5-b254-3127c45112f9
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area period Pair 81779fbadac7: P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area period Pair 81779fbadac7
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area period Pair 81779fbadac7 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg lattice Area period Pair 81779fbadac7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L46-L59

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_periodPair_81779fbadac7 (L : PeriodPair) :
    latticeArea L.lattice = |L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«latticeArea_periodPair» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_periodPair_81779fbadac7
