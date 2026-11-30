-- Prove2me | Theorems.hex_44.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_local_quot
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.exists_local_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:50:19.313919+00:00
-- url     : https://prove2.me/theorems/4428de70-db93-5c3f-a457-b86054be01b6
-- title:
--   Giv: exists local quot
-- statement:
--   The Giv construction uses the exists local quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultihomogeneousLiftToJoin.lean#L35-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultihomogeneousLiftToJoin.lean#L35-L94

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.exists_local_quot {Ω : Type} [Field Ω] [CharZero Ω] {X X' : Scheme.{0}} (ξ : Sp Ω ⟶ X) [IsDominant ξ] (f : X' ⟶ X)
    (U : X.Opens) [IsIso (f ∣_ U)] (ζ : Sp Ω ⟶ X') (hζ : ζ ≫ f = ξ) (hU : ⊤ ≤ ζ ⁻¹ᵁ (f ⁻¹ᵁ U))
    {W₀ : X.Opens} (hW₀ : IsAffineOpen W₀) {r : ℕ} (q : X' ⟶ PSpace ℚ r)
    (x' : Fin (r + 1) → Ω) (hx' : x' ≠ 0) (hq : ζ ≫ q = point ℚ x' hx') (t : X) (htU : t ∈ U) (htW : t ∈ W₀)
    (h₀ : ⊤ ≤ ξ ⁻¹ᵁ W₀) :
    ∃ l, x' l ≠ 0 ∧ ∃ b : Γ(X, W₀), t ∈ X.basicOpen b ∧
      ∀ i, ∃ a : Γ(X, W₀), x' i / x' l * valR ξ W₀ b = valR ξ W₀ a := by sorry
