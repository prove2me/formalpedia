-- Prove2me | Theorems.hex_0d.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_conj_mem_Xo
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece.conj_mem_Xo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:39:39.684884+00:00
-- url     : https://prove2.me/theorems/0d9c1260-b747-559c-8d8b-bcb4b821cbab
-- title:
--   Snc Piece: conj mem Xo
-- statement:
--   The Snc Piece construction uses the conj mem Xo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/PotentialsBoundedRegSettingEqReference.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/PotentialsBoundedRegSettingEqReference.lean#L118-L119

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece.conj_mem_Xo {z : (Σ k, J k) → ℂ} (hz : z ∈ D.Xo) : conjVec z ∈ D.Xo := by sorry
