-- Prove2me | Theorems.hex_1b.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_abs_gap_le
-- name    : GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.abs_gap_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:00:26.057222+00:00
-- url     : https://prove2.me/theorems/1b4141ed-ba04-598b-94b0-c05fd4c6910a
-- title:
--   Convergence I2: abs gap le
-- statement:
--   The Convergence I2 construction uses the abs gap le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerConvI2.lean#L39-L45

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.abs_gap_le (lam : Wt Ψ N) (τ : Ψ) (i : Fin N) :
    |PB.gap (fun x : Ψ × Fin N => lam x.1 x.2) (τ, i)| ≤
      |lam τ i| + (if h : (i : ℕ) + 1 < N then |lam τ ⟨(i : ℕ) + 1, h⟩| else 0) := by sorry
