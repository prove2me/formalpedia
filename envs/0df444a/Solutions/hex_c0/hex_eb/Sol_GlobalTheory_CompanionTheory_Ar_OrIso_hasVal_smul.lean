-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrIso.hasVal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:10:41.783344+00:00
-- url     : https://prove2.me/submissions/4c23a9ba-c55f-4ecd-95ca-10e5ed69bf5c

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_7a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareSecondStatement
import Definitions.hex_6c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareFirstStatement
import Definitions.hex_74.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompareStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsDenseNonvanishingStatement
import Definitions.hex_0c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
import Definitions.hex_2a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonThree
import Theorems.hex_0f.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_OrIso_aeval_smul_of_homog
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrIso
variable {K' K : Type} [Fintype K'] [Fintype K] {ι : K' → Type} [∀ k, Fintype (ι k)]
  {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.OrIso
theorem _root_.solution {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {a : K' → ℤ} {s : Ω} {z : (Σ k, ι k) → ℂ} {w : ℂ}
    (h : Small.HasVal y a s z w) {c : K' → ℂ} (hc : ∀ k, c k ≠ 0) :
    Small.HasVal y a s (fun p => c p.1 * z p) ((∏ k, c k ^ a k) * w) := by
  obtain ⟨dg, dh, g, h', hg, hh, hd, e, n, v⟩ := h
  have hP : ∀ d : K' → ℕ, (∏ k, c k ^ d k) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  refine ⟨dg, dh, g, h', hg, hh, hd, e, ?_, ?_⟩
  · rw [aeval_smul_of_homog hh]
    exact mul_ne_zero (hP _) n
  · rw [aeval_smul_of_homog hg, aeval_smul_of_homog hh, v]
    have : (∏ k, c k ^ dg k) = (∏ k, c k ^ a k) * ∏ k, c k ^ dh k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, hd k, zpow_add₀ (hc k), zpow_natCast, mul_comm]
    rw [this]
    ring
end GlobalTheory.CompanionTheory.Ar.OrIso
