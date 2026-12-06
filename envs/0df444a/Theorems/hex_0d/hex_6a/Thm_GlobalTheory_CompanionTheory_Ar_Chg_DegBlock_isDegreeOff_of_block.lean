-- Prove2me | Theorems.hex_0d.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isDegreeOff_of_block
-- name    : GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:26.036207+00:00
-- url     : https://prove2.me/theorems/0d6ac3eb-49b9-5982-a8bc-012cff9a62d7
-- title:
--   Deg Block: is Degree Off of block
-- statement:
--   The Deg Block construction uses the is Degree Off of block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L233-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L233-L270

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_d1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatementStatement
import Definitions.hex_a3.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexedStatement
import Definitions.hex_5b.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelationStatement
import Definitions.hex_db.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalyticStatement
import Definitions.hex_83.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindexStatement
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (D d : ℕ) (R₀ : AnLogRes (mCoordIdeal y₀) ⊤ D) (R : AnLogRes (mCoordIdeal y) ⊤ D) (h : R.X → R₀.X), Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → IsArithVar (mCoordIdeal y₀) (D + 1) → IsArithVar (mCoordIdeal y) (D + 1) → Birational y₀ → Birational y → HoloMap R.A R₀.A h → (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (blkV bk bx p))) → (letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) → 0 < d → ∃ br : Set R₀.X, IsDegreeOff R₀.A R.A h d br := by sorry
