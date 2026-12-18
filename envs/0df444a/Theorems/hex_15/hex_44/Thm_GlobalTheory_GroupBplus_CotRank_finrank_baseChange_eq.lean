-- Prove2me | Theorems.hex_15.hex_44.Thm_GlobalTheory_GroupBplus_CotRank_finrank_baseChange_eq
-- name    : GlobalTheory.GroupBplus.CotRank.finrank_baseChange_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:47.403589+00:00
-- url     : https://prove2.me/theorems/15441d4a-ddde-5950-b524-09c0bb8f49a4
-- title:
--   Cot Rank: finrank base Change eq
-- statement:
--   The Cot Rank construction uses the finrank base Change eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentRankEqOmegaRank.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentRankEqOmegaRank.lean#L15-L39

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentRankEqOmegaRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.CotRank

theorem GlobalTheory.GroupBplus.CotRank.finrank_baseChange_eq {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : ℕ) (c : M →ₗ[R] N) (hs : Function.Surjective c) (hk : ∀ w, c w = 0 ↔ ∃ w', w = (p : R) • w')
    (k : Type) [Field k] [Algebra R k] [CharP k p] :
    Module.finrank k (k ⊗[R] N) = Module.finrank k (k ⊗[R] M) := by sorry
