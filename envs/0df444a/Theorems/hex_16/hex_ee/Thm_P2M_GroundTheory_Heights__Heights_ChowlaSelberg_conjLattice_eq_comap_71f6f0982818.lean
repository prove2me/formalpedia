-- Prove2me | Theorems.hex_16.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_conjLattice_eq_comap_71f6f0982818
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_conjLattice_eq_comap_71f6f0982818
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:38.055579+00:00
-- url     : https://prove2.me/theorems/16ee1c3f-8c96-5169-bd6e-313cc99c6b53
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg conj Lattice eq comap 71f6f0982818: P2 M Ground Theory Heights  Heights Chowla Selberg conj Lattice eq comap 71f6f0982818
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg conj Lattice eq comap 71f6f0982818 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg conj Lattice eq comap 71f6f0982818 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PPhConj.lean#L34-L39

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_e9.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhConj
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
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_conjLattice_eq_comap_71f6f0982818 (Λ : Submodule ℤ ℂ) :
    conjLattice Λ =
      ZLattice.comap ℝ Λ Complex.conjLIE.toLinearEquiv.toLinearMap := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«conjLattice_eq_comap» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_conjLattice_eq_comap_71f6f0982818
