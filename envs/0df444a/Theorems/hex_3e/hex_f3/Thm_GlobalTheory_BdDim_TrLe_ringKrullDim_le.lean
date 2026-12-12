-- Prove2me | Theorems.hex_3e.hex_f3.Thm_GlobalTheory_BdDim_TrLe_ringKrullDim_le
-- name    : GlobalTheory.BdDim.TrLe.ringKrullDim_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:58:04.76041+00:00
-- url     : https://prove2.me/theorems/3ef38b8f-1cdd-57df-930c-b39943a494bd
-- title:
--   Tr Le: ring Krull Dim le
-- statement:
--   The Tr Le construction uses the ring Krull Dim le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosedLeOfTranscendenceBound.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosedLeOfTranscendenceBound.lean#L31-L59

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimQuotientLeOfMinimalPrimes
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_fd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim

theorem GlobalTheory.BdDim.TrLe.ringKrullDim_le {A K : Type} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {n : ℕ} (h : TrLe K n) : ringKrullDim A ≤ (n + 1 : ℕ) := by sorry
