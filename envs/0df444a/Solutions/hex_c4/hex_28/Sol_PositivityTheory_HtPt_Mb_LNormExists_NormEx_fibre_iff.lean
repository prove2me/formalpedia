-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LNormExists.NormEx.fibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:18:47.486027+00:00
-- url     : https://prove2.me/submissions/309a4c79-ecfc-4bd5-aa68-3f832aa2e526

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GenfibMap
import Definitions.hex_14.hex_7f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinClosure
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_c2.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLMorph
import Definitions.hex_f3.hex_ee.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormChart
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_16.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentreUnique
import Definitions.hex_db.hex_99.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFracExt
import Definitions.hex_05.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFiniteExt
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_93.hex_17.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormExists
import Theorems.hex_da.hex_94.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_map_chRing
import Theorems.hex_53.hex_76.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_unitAt_map
import Theorems.hex_3d.hex_a0.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_dom_of_eq
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_43.hex_2f.Thm_PositivityTheory_HtPt_Ma_regat_loc
import Theorems.hex_84.hex_18.Thm_PositivityTheory_HtPt_Mb_centre_unique
import Theorems.hex_5c.hex_ba.Thm_PositivityTheory_HtPt_Mb_dom_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LNormExists PositivityTheory.HtPt.Mb.LNormExists.NormEx
variable {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
  (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω']
  {κ' : Type} [Finite κ'] {y : κ' → Ω'} (M' : PModel o y) (f : M'.X ⟶ M.X) (e : κ → κ')
namespace PositivityTheory.HtPt.Mb.LNormExists.NormEx
theorem _root_.solution (hD : Dominates M'.ξ M.ξ f (algebraMap Ω Ω'))
    (hB : ∀ c, x c ≠ 0 → ∀ a : Ω', IsIntegral (chRing o (fun k => algebraMap Ω Ω' (x k)) c) a → a ∈ chRing o y (e c))
    (hC : ∀ c, x c ≠ 0 → ∀ p' : Cpt M'.ξ, (∀ j, algebraMap Ω Ω' (x j) / algebraMap Ω Ω' (x c) ∈ regAt M'.ξ p') →
      InChart M'.ξ y (e c) p')
    (c : κ) (p : Cpt M.ξ) (hp : InChart M.ξ x c p) (p' : Cpt M'.ξ) :
    f p'.1 = p.1 ↔ InChart M'.ξ y (e c) p' ∧
      ∀ u ∈ chRing o x c, (unitAt M.ξ p u ↔ unitAt M'.ξ p' (algebraMap Ω Ω' u)) := by
  have hr := PositivityTheory.HtPt.Ma.regat_loc o Ω κ x M c p hp
  constructor
  · intro h
    have hl := dom_of_eq hD h
    refine ⟨hC c hp.1 p' fun j => ?_, fun u hu => ⟨unitAt_map _ hl.1, hl.2 u (hr.1 u hu)⟩⟩
    rw [← map_div₀]
    exact hl.1 _ (hp.2 j)
  · rintro ⟨hp', hu⟩
    have hr' := PositivityTheory.HtPt.Ma.regat_loc o Ω' κ' y M' (e c) p' hp'
    have hA : ∀ u ∈ chRing o x c, algebraMap Ω Ω' u ∈ regAt M'.ξ p' := fun u hu' =>
      hr'.1 _ (hB c hp.1 _ (isIntegral_algebraMap (x := (⟨_, map_chRing x Ω' c u hu'⟩ :
        chRing o (fun k => algebraMap Ω Ω' (x k)) c))))
    have hl : (∀ a ∈ regAt M.ξ p, algebraMap Ω Ω' a ∈ regAt M'.ξ p') ∧
        ∀ a ∈ regAt M.ξ p, unitAt M'.ξ p' (algebraMap Ω Ω' a) → unitAt M.ξ p a := by
      refine ⟨fun a ha => ?_, fun a ha h => ?_⟩
      · obtain ⟨u, h1, v, h2, hv, rfl⟩ := (hr.2 a).1 ha
        have := ((hu v h2).1 hv).2.2
        rw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hA u h1) this
      · obtain ⟨u, h1, v, h2, hv, rfl⟩ := (hr.2 a).1 ha
        have h3 : unitAt M'.ξ p' (algebraMap Ω Ω' u) := by
          have h4 := Flat.ZUnit.mul h ((hu v h2).1 hv)
          have h5 : algebraMap Ω Ω' (u / v) * algebraMap Ω Ω' v = algebraMap Ω Ω' u := by
            rw [← map_mul, div_mul_cancel₀ _ hv.1]
          rwa [h5] at h4
        have h4 := Flat.ZUnit.mul ((hu u h1).2 h3) (Flat.ZUnit.inv hv)
        rwa [← div_eq_mul_inv] at h4
    obtain ⟨h', hl'⟩ := PositivityTheory.HtPt.Mb.dom_local M.X Ω M.ξ M'.X Ω' M'.ξ (algebraMap Ω Ω') f hD p'
    exact congrArg Subtype.val (PositivityTheory.HtPt.Mb.centre_unique M M'.ξ (algebraMap Ω Ω') p' ⟨f p'.1, h'⟩ p hl' hl)
end PositivityTheory.HtPt.Mb.LNormExists.NormEx
