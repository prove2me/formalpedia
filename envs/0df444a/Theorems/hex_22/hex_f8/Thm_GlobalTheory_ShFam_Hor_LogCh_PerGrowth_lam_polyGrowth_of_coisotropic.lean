-- Prove2me | Theorems.hex_22.hex_f8.Thm_GlobalTheory_ShFam_Hor_LogCh_PerGrowth_lam_polyGrowth_of_coisotropic
-- name    : GlobalTheory.ShFam.Hor.LogCh.PerGrowth.lam_polyGrowth_of_coisotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:03:11.518466+00:00
-- url     : https://prove2.me/theorems/22f88e3d-c255-55fb-a4f1-6111ad668257
-- title:
--   Per Growth: lam poly Growth of coisotropic
-- statement:
--   The Per Growth construction uses the lam poly Growth of coisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodsPolyGrowthOfBoundedCoisotropic.lean#L50-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodsPolyGrowthOfBoundedCoisotropic.lean#L50-L133

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLagrangianDualPairInCoisotropicStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMulStatement
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMulStatement
import Definitions.hex_47.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfRealIndependentIsotropicHermitianStatement
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsPeriodMatrixHermitianStatement
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydiscStatement
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImRealCombinationEqDotProductStatement
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRealCombinationsOfIndependentStatement
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthOfSpanningCombinationsStatement
import Definitions.hex_d1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthMatrixMulBoundedVectorsStatement
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsPolyGrowthOfBoundedCoisotropic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.PerGrowth

theorem GlobalTheory.ShFam.Hor.LogCh.PerGrowth.lam_polyGrowth_of_coisotropic : ∀ (n a g r : ℕ) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (M : Matrix (Fin r) (Fin r) ℝ) (W : Submodule ℝ (Fin r → ℝ)), DifferentiableOn ℂ lam (logDom n a) → (∀ s ∈ logDom n a, LinearIndependent ℝ (lam s) ∧ Submodule.span ℝ (Set.range (lam s)) = ⊤ ∧ ∃ Hm : Matrix (Fin g) (Fin g) ℂ, Hm.IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) ∧ ∀ i j, (hermForm Hm (lam s i) (lam s j)).im = M i j) → (∀ v : Fin r → ℝ, (∀ w ∈ W, v ⬝ᵥ M *ᵥ w = 0) → v ∈ W) → (∀ w ∈ W, ∃ C : ℝ, ∀ s ∈ logDom n a, ‖logExp a s‖ ≤ 1 / 2 → ‖∑ j, (w j : ℂ) • lam s j‖ ≤ C) → ∃ (C : ℝ) (k : ℕ), ∀ s ∈ logDom n a, ‖logExp a s‖ ≤ 1 / 2 → (∀ j : Fin n, (j : ℕ) < a → |(s j).im| ≤ Real.pi) → ‖lam s‖ ≤ C * (1 + ‖s‖) ^ k := by sorry
