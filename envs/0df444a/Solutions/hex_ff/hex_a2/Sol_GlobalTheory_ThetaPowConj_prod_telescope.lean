-- Prove2me | solution 1 for GlobalTheory.ThetaPowConj.prod_telescope
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:36:17.752135+00:00
-- url     : https://prove2.me/submissions/86c54b1e-e38e-428f-91bf-bb64f7bb2b8e

import Mathlib
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupPowValueEqOfConjugateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.ThetaMove
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPowConj
theorem _root_.solution {U : Type} [CommGroup U] (F G : ℕ → U) (n : ℕ) :
    ∏ i ∈ Finset.range n, (F i * G i * (F (i + 1))⁻¹) = F 0 * (∏ i ∈ Finset.range n, G i) * (F n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
    group
