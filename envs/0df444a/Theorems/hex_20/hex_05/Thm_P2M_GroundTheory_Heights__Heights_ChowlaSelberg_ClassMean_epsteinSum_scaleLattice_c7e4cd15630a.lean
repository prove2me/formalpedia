-- Prove2me | Theorems.hex_20.hex_05.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_epsteinSum_scaleLattice_c7e4cd15630a
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_epsteinSum_scaleLattice_c7e4cd15630a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:55.438857+00:00
-- url     : https://prove2.me/theorems/2005e7fb-b86a-51c5-b78c-c64e8c1b9805
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean epstein Sum scale Lattice c7e4cd15630a: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean epstein Sum scale Lattice c7e4cd1563
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean epstein Sum scale Lattice c7e4cd15630a construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean epstein Sum scale Lattice c7e4cd15630a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L61-L83

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_epsteinSum_scaleLattice_c7e4cd15630a (c : ℂ) (hc : c ≠ 0) (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    epsteinSum (scaleLattice c (latticeOfTau τ).lattice) s = kroneckerSum τ s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«epsteinSum_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_epsteinSum_scaleLattice_c7e4cd15630a
