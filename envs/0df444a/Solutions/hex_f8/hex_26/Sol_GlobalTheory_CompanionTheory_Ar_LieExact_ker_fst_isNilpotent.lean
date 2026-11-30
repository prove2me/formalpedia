-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieExact.ker_fst_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:47.214717+00:00
-- url     : https://prove2.me/submissions/b0bb64b8-6555-40c1-81b3-078f44425ba9

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_ce.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionTangentExact
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieExact
namespace GlobalTheory.CompanionTheory.Ar.LieExact
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R (DualNumber A)] (π : DualNumber A →ₐ[R] A)
    (h : ∀ b, π b = TrivSqZeroExt.fst b) : IsNilpotent (RingHom.ker (π : DualNumber A →+* A)) := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun a ha b hb => ?_)
  have ha' : TrivSqZeroExt.fst a = 0 := by rw [← h]; exact ha
  have hb' : TrivSqZeroExt.fst b = 0 := by rw [← h]; exact hb
  have : a * b = 0 := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha', hb']
  simp [this]
end GlobalTheory.CompanionTheory.Ar.LieExact
