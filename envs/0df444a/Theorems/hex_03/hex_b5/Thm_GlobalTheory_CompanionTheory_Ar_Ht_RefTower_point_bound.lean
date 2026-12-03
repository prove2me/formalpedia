-- Prove2me | Theorems.hex_03.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_point_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.RefTower.point_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:19:10.324162+00:00
-- url     : https://prove2.me/theorems/03b5b16f-43b9-5c59-a8a2-4a3970f7d3c0
-- title:
--   Ref Tower: point bound
-- statement:
--   The Ref Tower construction uses the point bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L141-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L141-L165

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

theorem GlobalTheory.CompanionTheory.Ar.Ht.RefTower.point_bound [DecidableEq Ψ] {II : IntersectionSystem} (hII : IsIntersectionSystem II) (M R : RootModel Ψ N)
    (i : R.Ω →+* M.Ω) (u : Option (Ψ × Fin N) → M.Ω) {C C₁ G t s b l : ℝ} (mu : Wt Ψ N)
    (hC₁ : 1 ≤ C₁) (hG : 0 ≤ G) (hs : 0 < s) (hs1 : s ≤ 1) (hb : 0 ≤ b) (hl : 0 ≤ l) (hmu : l1 mu ≤ G)
    (hRef : ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L R.P, -C₁ ≤ rootHt R 1 0 1 L w ∧
      -(C₁ * Real.log (2 + C₁ + rootHt R 1 0 1 L w)) - C₁ ≤ rootHt R 1 mu 0 L w)
    (hClose : Close M R i u (C * b)) (hA : ArchBetween M R i u t mu s (-(C * l) - C) C)
    {W : Ideal (MRing M.ι)} (hW : M.IsPt W) :
    ∃ x, -C₁ ≤ x ∧ s * x - (C₁ + |C| * (G + 2) + 1) * Real.log (2 + (C₁ + |C| * (G + 2) + 1) + x) -
      (C₁ + |C| * (G + 2) + 1) * l - (C₁ + |C| * (G + 2) + 1) * b - (C₁ + |C| * (G + 2) + 1) ≤
        M.ht II t mu s W := by sorry
