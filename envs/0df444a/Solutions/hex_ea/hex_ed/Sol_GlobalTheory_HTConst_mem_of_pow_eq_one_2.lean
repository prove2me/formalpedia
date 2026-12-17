-- Prove2me | solution 2 for GlobalTheory.HTConst.mem_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:30:45.476208+00:00
-- url     : https://prove2.me/submissions/e432295f-08db-4e45-8a6c-17ea8af1f922

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.HTConst
theorem _root_.solution {K : Type} [Field K] (W : ValuationSubring K) {z : K} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) :
    z ∈ W := by
  rcases W.mem_or_inv_mem z with hz | hz
  · exact hz
  have e : z⁻¹ ^ (N - 1) = z := by
    rw [inv_pow, inv_eq_iff_eq_inv, eq_comm]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hN, h]
  rw [← e]
  exact W.pow_mem hz _
