-- Prove2me | Theorems.hex_00.hex_c2.Thm_GlobalTheory_CmpEx_wtS
-- name    : GlobalTheory.CmpEx.wtS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:49:49.105077+00:00
-- url     : https://prove2.me/theorems/00c2d642-8a80-5ccf-87fb-a51231e00353
-- title:
--   Cmp Ex: wt S
-- statement:
--   The Cmp Ex construction uses the wt S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolynomialModelValueRationalStep.lean#L114-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolynomialModelValueRationalStep.lean#L114-L224

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelValueRationalStep
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CmpEx

theorem GlobalTheory.CmpEx.wtS : ∀ (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C} (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (j : ℕ), j + 1 < D.R.m → ∀ (τ : D.what₂.Tau), 0 ≤ shiftOf (lamTG M (j + 1)) τ + twB D u μ (j + 1) τ ∧ ∀ r : Fin (D.R.N (j + 1)), (M.lam (j + 1) τ).natW r + (shiftOf (lamTG M (j + 1)) τ + twB D u μ (j + 1) τ).toNat = extNu (D.R.N (j + 1)) (nuT D u j) τ r := by sorry
