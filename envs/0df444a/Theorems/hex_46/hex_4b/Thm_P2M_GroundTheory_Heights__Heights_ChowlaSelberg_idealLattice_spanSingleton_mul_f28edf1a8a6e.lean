-- Prove2me | Theorems.hex_46.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_f28edf1a8a6e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_f28edf1a8a6e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:59.345215+00:00
-- url     : https://prove2.me/theorems/464bcd9e-02e3-5a52-bd8b-301713eec315
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul f28edf1a8a6e: P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul f28edf1a8a6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul f28edf1a8a6e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg ideal Lattice span Singleton mul f28edf1a8a6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdealPrincipal.lean#L28-L47

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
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
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_f28edf1a8a6e (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (x : K) :
    idealLattice σ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) * L.lattice =
      scaleLattice (σ x) L.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«idealLattice_spanSingleton_mul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_f28edf1a8a6e
