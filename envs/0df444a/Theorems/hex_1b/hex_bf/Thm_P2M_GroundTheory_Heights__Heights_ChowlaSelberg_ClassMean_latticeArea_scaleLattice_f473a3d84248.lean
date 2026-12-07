-- Prove2me | Theorems.hex_1b.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_scaleLattice_f473a3d84248
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_scaleLattice_f473a3d84248
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:01.106877+00:00
-- url     : https://prove2.me/theorems/1bbfd164-bf86-5d7d-b0c7-7e5f37ade98b
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area scale Lattice f473a3d84248: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area scale Lattice f473a3d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area scale Lattice f473a3d84248 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area scale Lattice f473a3d84248 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L51-L59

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_scaleLattice_f473a3d84248 (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    latticeArea (scaleLattice c (latticeOfTau τ).lattice) = ‖c‖ ^ 2 * τ.im := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«latticeArea_scaleLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_scaleLattice_f473a3d84248
