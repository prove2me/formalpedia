-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartTie.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:45.06429+00:00
-- url     : https://prove2.me/submissions/345fdfa0-7bc9-439e-93dd-509518a10537

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Theorems.hex_43.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_regAt_iff
import Theorems.hex_7f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_genMap_germ_eq_stalk_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.ChartTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
  {c : κ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.ChartTie
theorem _root_.solution (hT : CoordTie ℤ ξ x) (hc : x c ≠ 0) {p : Cpt ξ} (hp : InChart ξ x c p) (V : X.Opens)
    (hV : p.1 ∈ V) : ∃ f ∈ chartRing ℤ x c, unitAt ξ p f ∧
      ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q f → q.1 ∈ V := by
  obtain ⟨U, hU, hmem⟩ := hT.affine c hc
  have hpU : p.1 ∈ U := (hmem p.1).2 ⟨p.2, hp⟩
  obtain ⟨s, hsV, hps⟩ := hU.exists_basicOpen_le (V := V) ⟨p.1, hV⟩ hpU
  have hη : genPt ξ ∈ U := p.2.mem_open U.isOpen hpU
  obtain ⟨a, ha⟩ : ∃ a, a = (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ U (genPt ξ) hη s) := ⟨_, rfl⟩
  have hUq : ∀ q : Cpt ξ, InChart ξ x c q → q.1 ∈ U := fun q hq => (hmem q.1).2 ⟨q.2, hq⟩
  have hval : ∀ (q : Cpt ξ) (hq : q.1 ∈ U), genMap ξ q (X.presheaf.germ U q.1 hq s) = a := fun q hq => by
    rw [ha]
    exact genMap_germ_eq_stalk_closed ξ q U hq hη s
  refine ⟨a, (hT.ring c hc a).2 fun q hq => mem_regAt_iff.2 ⟨_, hval q (hUq q hq)⟩, ?_, ?_⟩
  · have hu : IsUnit (X.presheaf.germ U p.1 hpU s) := (X.mem_basicOpen s p.1 hpU).1 hps
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    have h1 : a * genMap ξ p t = 1 := by
      rw [← hval p hpU, ← map_mul, ht, map_one]
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨ha0, mem_regAt_iff.2 ⟨_, hval p hpU⟩, mem_regAt_iff.2 ⟨t, ?_⟩⟩
    exact eq_inv_of_mul_eq_one_right h1
  · intro q hq hu
    obtain ⟨h0, -, hi⟩ := hu
    obtain ⟨t, ht⟩ := mem_regAt_iff.1 hi
    have hqU := hUq q hq
    have h1 : X.presheaf.germ U q.1 hqU s * t = 1 := hT.gen.inj q (by
      rw [map_mul, hval q hqU, ht, map_one, mul_inv_cancel₀ h0])
    exact hsV ((X.mem_basicOpen s q.1 hqU).2 (isUnit_iff_exists_inv.2 ⟨t, h1⟩))
end GlobalTheory.CompanionTheory.Ar.ChartTie
