-- Prove2me | Theorems.hex_0f.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FinAll_exists_basis_of_finrank
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FinAll.exists_basis_of_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:03:58.113844+00:00
-- url     : https://prove2.me/theorems/0fcbf95b-f197-5b91-b7be-f620ed9a9255
-- title:
--   Fin All: exists basis of finrank
-- statement:
--   The Fin All construction uses the exists basis of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L129-L135

import Mathlib
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_ff.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasisStatement
import Definitions.hex_f6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBoundStatement
import Definitions.hex_13.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeValuationAgreeStatement
import Definitions.hex_b1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicFrameStatement
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FinAll
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.FinAll.exists_basis_of_finrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Submodule K V) {n : ℕ} (h : Module.finrank K S = n) :
    ∃ v : Fin n → V, LinearIndependent K v ∧ Submodule.span K (Set.range v) = S := by sorry
