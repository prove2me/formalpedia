-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrIso.join_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:10:55.866191+00:00
-- url     : https://prove2.me/submissions/3997bb62-3dfd-48cf-8206-a4e1c9d615d4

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
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_OrIso_rename_mem
import Theorems.hex_ec.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_OrIso_block_ne
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_37.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_rename_mem
import Theorems.hex_2a.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_eval_map_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S S₀ : Finset ℕ}
  {M R : RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
namespace GlobalTheory.CompanionTheory.Ar.OrIso
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
    {y : (Σ k, J k) → Ω} {κ : M.K → K} {v : (Σ k, M.ι k) → Σ k, J k} {κR : R.K → K}
    {vR : (Σ k, R.ι k) → Σ k, J k} (hv : IsBlockMap κ v) (hvR : IsBlockMap κR vR) (i : R.Ω →+* M.Ω)
    (j : M.Ω →+* Ω) (hy : ∀ p, y (v p) = j (M.y p)) (hyR : ∀ p, y (vR p) = j (i (R.y p)))
    {z : (Σ k, J k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    (fun q => z (Cmp.joinVec v vR q)) ∈ Small.ptsOver ℂ (mCoordIdeal (Ht.joinOf M R i)) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rintro (k | k)
    · exact block_ne hv hz.1 k
    · exact block_ne hvR hz.1 k
  · have hu : ∀ p, (Cmp.joinVec v vR p).1 = Sum.elim κ κR p.1 := by
      rintro ⟨k | k, a⟩
      · exact hv.2.2.1 ⟨k, a⟩
      · exact hvR.2.2.1 ⟨k, a⟩
    have hyJ : ∀ p, y (Cmp.joinVec v vR p) = j (Ht.joinOf M R i p) := by
      rintro ⟨k | k, a⟩
      · exact hy ⟨k, a⟩
      · exact hyR ⟨k, a⟩
    have h1 := hz.2 _ (rename_mem hu j hyJ hq)
    rw [Small.LineModel.eval_map_eq, aeval_rename] at h1
    exact h1
end GlobalTheory.CompanionTheory.Ar.OrIso
