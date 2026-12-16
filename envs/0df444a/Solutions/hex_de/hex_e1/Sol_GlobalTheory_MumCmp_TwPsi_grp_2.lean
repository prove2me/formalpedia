-- Prove2me | solution 2 for GlobalTheory.MumCmp.TwPsi.grp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:30:16.543657+00:00
-- url     : https://prove2.me/submissions/0a073c4a-881e-4f0c-9f14-39af2a02d46a

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_fa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegOfSameTorusTwist
import Definitions.hex_ec.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpOfVal
import Definitions.hex_1c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiTwistedEqPsiMulCharacterOfPoint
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
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.TwPsi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.PsiCompare GlobalTheory.MumCmp.Point
variable {R : Type} [CommRing R] [IsDomain R]
theorem _root_.solution {U : Type} [CommGroup U] {ψ0 ψ₂0 rig rig₂ W1 ψ G Wc ψ₂ : U} (h0 : ψ0 = W1⁻¹ * ψ₂0)
    (c0 : ψ0 * rig = ψ₂0 * rig₂) (c : ψ * G * rig = Wc⁻¹ * W1 * (ψ₂ * rig₂)) : ψ * G = Wc⁻¹ * ψ₂ := by
  subst h0
  have hr : rig = W1 * rig₂ := by
    have := congrArg (fun t => W1 * ψ₂0⁻¹ * t) c0
    calc rig = W1 * ψ₂0⁻¹ * (W1⁻¹ * ψ₂0 * rig) := by
          simp [_root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc]
      _ = W1 * ψ₂0⁻¹ * (ψ₂0 * rig₂) := this
      _ = W1 * rig₂ := by simp [_root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc]
  rw [hr] at c
  apply mul_right_cancel (b := W1 * rig₂)
  rw [c]; ac_rfl
