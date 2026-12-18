-- Prove2me | Theorems.hex_35.hex_0a.Thm_GlobalTheory_BigCell_sum_mix
-- name    : GlobalTheory.BigCell.sum_mix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:53:18.562363+00:00
-- url     : https://prove2.me/theorems/350af367-3e0c-5c57-a2ee-62a1a6018889
-- title:
--   Big Cell: sum mix
-- statement:
--   The Big Cell construction uses the sum mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernHeight.lean#L107-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernHeight.lean#L107-L185

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
import Definitions.hex_bf.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineSpaceCoveredSmoothOfRelativeDimensionAdd
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_2c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartBigCellStatement
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBigCellMetricStatement
import Definitions.hex_bc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegrationDensitiesStatement
import Definitions.hex_a1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecompositionStatement
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctionalStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDiscriminantBigCellStatement
import Definitions.hex_3d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationMixedCoefficientStatement
import Definitions.hex_ae.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernHeight
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.BigCell
variable {ι : Type} [Fintype ι] {r : ι → ℕ}
open MvPolynomial

theorem GlobalTheory.BigCell.sum_mix {μ : Type} [Fintype μ] {e D : ℕ} (ε : Fin (D + 1) ≃ Fin (e + 1) ⊕ (Σ a, Low (r a))) (a : ι)
    {P : MvPolynomial μ ℝ} (hP : P.IsHomogeneous e) (N : μ → Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) :
    ∃ W : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ, ∀ {κ : Type} [Fintype κ] {x : (Σ a, Fin (r a)) → κ} {y : μ → κ}
      {I : Type} [Fintype I] {c : I → ℝ} {n : I → κ → ℤ},
      ∑ j, c j • lin (fun i => (n j i : ℝ)) ^ D = rename x (vdm r) * rename y P →
      ∀ (C : κ → Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ) (J : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ)
        (Θ : (Σ a, Fin (r a)) → Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ),
        (∀ z, C (x z) = chg J (blk ε (Θ z) fun t => rootDiag 0 z (some t))) → (∀ m, C (y m) = chg J (blk ε (N m) 0)) →
        ∑ j, c j * mix D (∑ i, (n j i : ℂ) • C i) (chg J (blk ε 0 fun t => bcDiag a (some t))) =
          ‖J.det‖ ^ 2 * ∑ i : Fin (r a), ((r a : ℝ) - 1 - 2 * (i : ℕ)) * (W * Θ ⟨a, i⟩).trace.re := by sorry
