-- Prove2me | Theorems.hex_32.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_CoordK_side_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.CoordK.side_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:04:26.104169+00:00
-- url     : https://prove2.me/theorems/32ce2b99-2882-564a-8261-6dafd4093216
-- title:
--   Coord K: side eq
-- statement:
--   The Coord K construction uses the side eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TopCmp.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TopCmp.lean#L16-L47

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_19.hex_42.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TopCmp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.CoordK

theorem GlobalTheory.CompanionTheory.Ar.Cmp.CoordK.side_eq (II : IntersectionSystem) (hPF : HasPFCoord II)
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Kᵢ : Type} [Fintype Kᵢ] {ιᵢ : Kᵢ → Type} [∀ k, Fintype (ιᵢ k)]
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {κᵢ : Kᵢ → K} {vᵢ : (Σ k, ιᵢ k) → Σ k, ι k} {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k}
    {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω}
    {D : ℕ} {σᵢ τ : Type} {Sᵢ : AnSys D σᵢ} {S : AnSys D τ}
    (Reᵢ : Realis Sᵢ (mCoordIdeal (y ∘ vᵢ))) (Re : Realis S (mCoordIdeal y')) (e : σᵢ → τ)
    (hbᵢ : IsBlockMap κᵢ vᵢ) (hb : IsBlockMap κ v) (hyv : y' ∘ v = y) (hfn : blockFnField y' = blockFnField y)
    (hdeg : Re.deg = 1) (hpull : ∀ a t, IsPullHerm (κ ∘ κᵢ) (v ∘ vᵢ) (Reᵢ.line a t) (Re.line (e a) t))
    (w : Fin (D + 1) → σᵢ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ Sᵢ.t₀) :
    (IntermediateField.relfinrank (blockFnField (y ∘ vᵢ)) (blockFnField y) : ℝ) *
        II Kᵢ ιᵢ (mCoordIdeal (y ∘ vᵢ)) (D + 1) (fun j => Reᵢ.line (w j) t) =
      Re.num II t (fun j => e (w j)) := by sorry
