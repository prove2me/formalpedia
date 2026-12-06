-- Prove2me | Theorems.hex_1f.hex_ec.Thm_GlobalTheory_FibSlope_log_det_rhoMat
-- name    : GlobalTheory.FibSlope.log_det_rhoMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:50.111075+00:00
-- url     : https://prove2.me/theorems/1fec6fa4-dd7f-5b19-ad9e-9e6cefa430bf
-- title:
--   Fib Slope: log det rho Mat
-- statement:
--   The Fib Slope construction uses the log det rho Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeDualWeylFibreLatticeGe.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeDualWeylFibreLatticeGe.lean#L40-L56

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_08.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSlopeSqLocalMatricesEqDeterminantsStatement
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerProductFamilyMulOneDet
import Definitions.hex_94.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatCharPowEqDetPow
import Definitions.hex_dc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylGramDeterminantLeDimPowDimStatement
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatrices
import Definitions.hex_1f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeDualWeylFibreLatticeGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FibSlope
variable {K : Type} [Field K] {φ : K → ℝ} (hφ : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y)
include hφ

theorem GlobalTheory.FibSlope.log_det_rhoMat [CharZero K] {n : ℕ} {la : Fin n → ℕ} (hla : Antitone la) {g : Matrix (Fin n) (Fin n) K}
    (hg : g.det ≠ 0) : (rhoMat la g).det ≠ 0 ∧
      φ (rhoMat la g).det = (dim la : ℝ) * ((size la : ℝ) / (n : ℝ) * φ g.det) := by sorry
