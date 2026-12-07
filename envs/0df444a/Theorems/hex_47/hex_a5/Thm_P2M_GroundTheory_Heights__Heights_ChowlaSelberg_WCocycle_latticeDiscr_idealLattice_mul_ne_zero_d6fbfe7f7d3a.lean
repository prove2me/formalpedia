-- Prove2me | Theorems.hex_47.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_idealLattice_mul_ne_zero_d6fbfe7f7d3a
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_idealLattice_mul_ne_zero_d6fbfe7f7d3a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:33.893916+00:00
-- url     : https://prove2.me/theorems/47a554cd-7334-546e-bf5f-0ca2f821a922
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle lattice Discr ideal Lattice mul ne zero d6fbfe7f7d3a: P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle lattice Discr ideal Lattic
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle lattice Discr ideal Lattice mul ne zero d6fbfe7f7d3a construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle lattice Discr ideal Lattice mul ne zero d6fbfe7f7d3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L46-L58

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_79.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_WCocycleFull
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
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_idealLattice_mul_ne_zero_d6fbfe7f7d3a (S : PrimeDiscriminant K) (σ : K →+* ℂ)
    (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    latticeDiscr (idealLattice σ ↑𝔟 * L.lattice) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WCocycle».«latticeDiscr_idealLattice_mul_ne_zero» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_idealLattice_mul_ne_zero_d6fbfe7f7d3a
