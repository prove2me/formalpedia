-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KoszulCount.bertini_cotIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:54.968486+00:00
-- url     : https://prove2.me/submissions/4699b3df-7382-45ea-b06d-6cf64eb36349

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Definitions.hex_30.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodStalks
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSectionsCotangentIndep
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_CompanionTheory_KoszulCount_cotangent_independent_unit_mul
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_CompanionTheory_KoszulCount_germ_chart_eq
import Theorems.hex_ab.hex_7e.Thm_GlobalTheory_CompanionTheory_KoszulCount_bertini_on_affine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_affine_chart_cover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.QCoh
open IsLocalRing
open GlobalTheory.CompanionTheory.KoszulCount
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KoszulCount
namespace GlobalTheory.CompanionTheory.KoszulCount
theorem _root_.solution : ∀ (Y : Var ℂ) (L : LB Y.X), L.IsLB → ∀ (n d : ℕ) (b : Fin n → L.Sec), (⨆ j, nonzeroLocus (b j) = ⊤) → ∃ Q : MvPolynomial (Fin d × Fin n) ℂ, Q ≠ 0 ∧ ∀ C : Fin d → Fin n → ℂ, MvPolynomial.eval (fun p => C p.1 p.2) Q ≠ 0 → CotIndep (fun k => ∑ j, algebraMap ℂ Γ(Y.X, ⊤) (C k j) • b j) := by
  intro Y L hL n d b hb
  classical
  haveI : CompactSpace Y.X := (Var.isNoetherian_X Y).toCompactSpace
  obtain ⟨m, V, c, hVa, hVc, hcov⟩ := ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.exists_affine_chart_cover L hL
  choose Q hQ hQu using fun k : Fin m => bertini_on_affine Y L n d b (c k) (hVa k) (hVc k)
  refine ⟨∏ k, Q k, Finset.prod_ne_zero_iff.2 fun k _ => hQ k, fun C hC => ?_⟩
  intro x i hx
  have hCk : ∀ k, MvPolynomial.eval (fun p => C p.1 p.2) (Q k) ≠ 0 := by
    intro k
    rw [map_prod] at hC
    exact Finset.prod_ne_zero_iff.1 hC k (Finset.mem_univ _)
  have hxV : x ∈ ⨆ k, V k := by rw [hcov]; trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hxV
  have hnz : ∃ p, x ∈ nonzeroLocus (b p) := by
    have : x ∈ ⨆ j, nonzeroLocus (b j) := by rw [hb]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this
  have h6 := hQu k (fun p => C p.1 p.2) (hCk k) x hk hnz
  refine cotangent_independent_unit_mul _ _
    (IsUnit.map (ConcreteCategory.hom (Y.X.presheaf.germ (L.U i ⊓ L.U (c k)) x ⟨hx, hVc k hk⟩))
      (L.g i (c k)).isUnit).unit (fun j => ?_) h6
  rw [IsUnit.unit_spec]
  exact germ_chart_eq _ i (c k) hx (hVc k hk)
end GlobalTheory.CompanionTheory.KoszulCount
