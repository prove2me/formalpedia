-- Prove2me | solution 1 for GlobalTheory.LatSumCmp.defCoord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:46:04.143123+00:00
-- url     : https://prove2.me/submissions/9eac41e8-41fc-4716-944a-729c0ffcfe5d

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
theorem solution (φ : I → E →+* ℂ) (z : I → ℂ) (hz : z ∈ polydisc I) (x : E) (hx : x ≠ 0) (i : I) :
    defCoord φ z x i ≠ 0 := by
  have hz' : ‖z i‖ < 1 := hz i
  have hw : φ i x ≠ 0 := (map_ne_zero (φ i)).mpr hx
  have hwn : 0 < ‖φ i x‖ := norm_pos_iff.mpr hw
  intro h
  simp only [GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.defCoord] at h
  have h2 : φ i x = -(z i * starRingEnd ℂ (φ i x)) := eq_neg_of_add_eq_zero_left h
  have h3 := congrArg norm h2
  rw [norm_neg, norm_mul, Complex.norm_conj] at h3
  nlinarith
