-- Prove2me | Theorems.hex_32.hex_5f.Thm_GlobalTheory_LatChain_exists_prime_natCast_mem
-- name    : GlobalTheory.LatChain.exists_prime_natCast_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:15:38.252059+00:00
-- url     : https://prove2.me/theorems/325f2c60-5730-5bc3-ba0d-2020baa895d8
-- title:
--   Lat Chain: exists prime nat Cast mem
-- statement:
--   The Lat Chain construction uses the exists prime nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorTrivialAwayFromBadPrimes.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorTrivialAwayFromBadPrimes.lean#L13-L35

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorTrivialAwayFromBadPrimes
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_Reg_exists_prime_natCast_mem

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain

theorem GlobalTheory.LatChain.exists_prime_natCast_mem {R : Type} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    ∀ n : ℕ, n ≠ 0 → (n : R) ∈ P → ∃ l : ℕ, l.Prime ∧ (l : R) ∈ P := by sorry
