-- Prove2me | Theorems.hex_0f.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_exists_algHom
-- name    : GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.exists_algHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:36.000223+00:00
-- url     : https://prove2.me/theorems/0ff53471-4da8-52a5-9201-67e375b25028
-- title:
--   Read Fin Test: exists alg Hom
-- statement:
--   The Read Fin Test construction uses the exists alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsAlgPtOff.lean#L58-L65

import Mathlib
import Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest.exists_algHom (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] (p : ℕ)
    [Fact p.Prime] : ∃ ψ : B →ₐ[ℚ] PadicAlgCl p, ∀ b, IsAlgebraic ℚ (ψ b) := by sorry
