-- Prove2me | Theorems.hex_15.hex_0e.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_hasSum_box
-- name    : GlobalTheory.CompanionTheory.FexTheta.ProdSum.hasSum_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:06.609644+00:00
-- url     : https://prove2.me/theorems/150e167f-cfe7-5324-868f-9f231393f6fd
-- title:
--   Prod Sum: has Sum box
-- statement:
--   The Prod Sum construction uses the has Sum box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L105-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L105-L154

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits

theorem GlobalTheory.CompanionTheory.FexTheta.ProdSum.hasSum_box {P : Type} (Sp : P → Prop) (B : Finset P) (A : P → Finset ℤ)
    (hA : ∀ v, ∀ k ∈ A v, k ≠ 0 → Sp v) (G : P → ℤ → ℂ)
    (a : {m : P →₀ ℤ // ∀ v, m v ≠ 0 → Sp v} → ℂ)
    (hin : ∀ m : {m : P →₀ ℤ // ∀ v, m v ≠ 0 → Sp v}, (∀ v ∉ B, m.1 v = 0) → (∀ v ∈ B, m.1 v ∈ A v) →
      a m = ∏ v ∈ B, G v (m.1 v))
    (hout : ∀ m : {m : P →₀ ℤ // ∀ v, m v ≠ 0 → Sp v}, ¬ ((∀ v ∉ B, m.1 v = 0) ∧ (∀ v ∈ B, m.1 v ∈ A v)) →
      a m = 0) :
    HasSum a (∏ v ∈ B, ∑ k ∈ A v, G v k) := by sorry
