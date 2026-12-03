-- Prove2me | Theorems.hex_35.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_transfer
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.RefTower.transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:19:10.55054+00:00
-- url     : https://prove2.me/theorems/35629b41-ee78-5887-a799-3c3da6ce5284
-- title:
--   Ref Tower: transfer
-- statement:
--   The Ref Tower construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L106-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L106-L139

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.RefTower.transfer [DecidableEq Ψ] (M R : RootModel Ψ N) (i : R.Ω →+* M.Ω) (u : Option (Ψ × Fin N) → M.Ω)
    (c t s lo hi : ℝ) (lam : Wt Ψ N) (hC : Close M R i u c) (hA : ArchBetween M R i u t lam s lo hi)
    (L : Type) [Field L] [NumberField L] (w : (Σ k, M.ι k) → L) (hw : w ∈ ptsOver L M.P) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (v : (Σ k, R.ι k) → F), v ∈ ptsOver F R.P ∧
      rootHt M t lam s L w - rootHt R 1 lam s F v ∈
        Set.Icc (lo - (l1 lam + |s|) * c) (hi + (l1 lam + |s|) * c) := by sorry
