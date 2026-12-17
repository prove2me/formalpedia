-- Prove2me | Theorems.hex_40.hex_15.Thm_GlobalTheory_LatChain_exists_pid_subring_pInt
-- name    : GlobalTheory.LatChain.exists_pid_subring_pInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:34.09814+00:00
-- url     : https://prove2.me/theorems/401527bb-1372-5c96-8122-1385c0502e68
-- title:
--   Lat Chain: exists pid subring p Int
-- statement:
--   The Lat Chain construction uses the exists pid subring p Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPidSubringPIntegral.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPidSubringPIntegral.lean#L10-L32

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrime
import Definitions.hex_5c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPidSubringPIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain

theorem GlobalTheory.LatChain.exists_pid_subring_pInt : ∀ (K : Type) [Field K] [CharZero K] (p : ℕ), p.Prime → ∀ s : Finset K,
    (∀ f ∈ s, IsIntegral ℤ f) → ∃ R : Subring K, IsPrincipalIdealRing R ∧ (∀ f ∈ s, f ∈ R) ∧ ∀ f ∈ R, PInt p f := by sorry
