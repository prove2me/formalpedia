-- Prove2me | Theorems.hex_35.hex_cf.Thm_ReciprocityTheory_PGsh_Up_theta_kill
-- name    : ReciprocityTheory.PGsh.Up.theta_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T17:46:14.524522+00:00
-- url     : https://prove2.me/theorems/35cf5d41-de64-5bbc-a296-e58db4a91f29
-- title:
--   Up: theta kill
-- statement:
--   The Up construction uses the theta kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ThetaQSurj.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ThetaQSurj.lean#L25-L32

import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_DualLattices_MulVecMemPP
import Definitions.hex_a8.hex_ad.Def_ReciprocityTheory_DualLattices_ThetaQSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp}

theorem ReciprocityTheory.PGsh.Up.theta_kill (U : UnramData p g v R O σ cp H) {τ σ' : Fin U.m} (h : σ' ≠ τ) (μ : Fin g → R) :
    thetaL U τ ((U.εL σ')ᵀ *ᵥ μ) = 0 := by sorry
