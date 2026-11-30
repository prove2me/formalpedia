-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:36.991233+00:00
-- url     : https://prove2.me/submissions/3b8190a8-8e19-4460-affd-a77de3f37c7c

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_11.hex_a6.Thm_PositivityTheory_HtPt_Ci_isUnit_regAt
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_05.hex_32.Thm_GlobalTheory_T_existsUnique_centre_local_hom
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {κ : Type} {x : κ → Ω} (tie : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) {K : Type} [Field K]
    (ψ : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* K) :
    ∃ z : Spec (CommRingCat.of K) ⟶ X,
      ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), ValAt ξ z (a : Ω) (ψ a) := by
  have hI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨p, ⟨hp, hu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ κ x tie c hc _ hI
  have hle : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), (a : Ω) ∈ regAt ξ p := fun a =>
    (tie.ring c hc a).1 a.2 p hp
  let ι : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* regAt ξ p :=
    (Algebra.adjoin ℤ (Set.range fun j => x j / x c)).val.toRingHom.codRestrict _ hle
  let _ := ι.toAlgebra
  have hsurj : ∀ a : regAt ξ p, ∃ s t, s ∉ RingHom.ker ψ ∧ a * ι s = ι t := by
    intro a
    obtain ⟨s, hs, h1, h2⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ κ x tie c p hp a).1 a.2
    exact ⟨⟨s, hs⟩, ⟨_, h2⟩, (hu _).2 h1, Subtype.ext (mul_comm _ _)⟩
  have hloc : IsLocalization (RingHom.ker ψ).primeCompl (regAt ξ p) := by
    refine (isLocalization_iff _ _).2 ⟨fun s => isUnit_regAt ((hu s).1 s.2), fun a => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨s, t, hs, h⟩ := hsurj a
      exact ⟨⟨t, s, hs⟩, h⟩
    · exact ⟨1, by rw [show a = b from Subtype.ext (congrArg (fun u : regAt ξ p => (u : Ω)) hab)]⟩
  let φ : regAt ξ p →+* K := IsLocalization.lift (M := (RingHom.ker ψ).primeCompl) (g := ψ)
    fun s => IsUnit.mk0 _ s.2
  have hφ : ∀ a, φ (ι a) = ψ a := fun a => IsLocalization.lift_eq _ a
  have hl : IsLocalHom φ := ⟨fun a ha => by
    obtain ⟨s, t, hs, h⟩ := hsurj a
    have h1 := congrArg φ h
    rw [map_mul, hφ, hφ] at h1
    have ht : t ∉ RingHom.ker ψ := fun h0 => mul_ne_zero ha.ne_zero hs (h1.trans h0)
    exact isUnit_of_mul_isUnit_left (h ▸ isUnit_regAt (a := ι t) ((hu t).1 ht))⟩
  obtain ⟨z, ⟨-, hz⟩, -⟩ := GlobalTheory.T.existsUnique_centre_local_hom X Ω ξ tie.gen p K φ hl
  exact ⟨z, fun a => hφ a ▸ hz (ι a)⟩
end PositivityTheory.HtPt.Ci
