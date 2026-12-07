-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaledPair_lattice_b96e52891f9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:58.083127+00:00
-- url     : https://prove2.me/submissions/218f9af1-95e5-4f1c-91e5-cefe81c3440e

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
import Theorems.hex_d7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_scaleLattice_latticeOfTau_66d9722f64a3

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
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
theorem _root_.solution (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    (scaledPair c hc τ).lattice = scaleLattice c (latticeOfTau τ).lattice := by
  rw [scaleLattice_latticeOfTau]; rfl
end GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
