-- Prove2me | Theorems.hex_3d.hex_22.Thm_GlobalTheory_AffineIdealGlue_exists_pow_mul_mem_glueIdeal
-- name    : GlobalTheory.AffineIdealGlue.exists_pow_mul_mem_glueIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:43.296815+00:00
-- url     : https://prove2.me/theorems/3d223c47-b26e-497e-8035-802e3dafc575
-- title:
--   Affine Ideal Glue: exists pow mul mem glue Ideal
-- statement:
--   The Affine Ideal Glue construction uses the exists pow mul mem glue Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDataOfCompatible.lean#L54-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDataOfCompatible.lean#L54-L107

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.AffineIdealGlue
variable {X : Scheme.{0}}
variable {𝒜 : Set X.affineOpens} {k : ∀ W : X.affineOpens, Ideal Γ(X, W)}
  (hk : ∀ W ∈ 𝒜, ∀ (W' : X.affineOpens) (h : W' ≤ W),
    (k W).map (X.presheaf.map (homOfLE h).op).hom = k W')
include hk

theorem GlobalTheory.AffineIdealGlue.exists_pow_mul_mem_glueIdeal (h𝒜 : ∀ W ∈ 𝒜, ∀ W' : X.affineOpens, W' ≤ W → W' ∈ 𝒜)
    (hcov : ∀ x : X, ∃ W ∈ 𝒜, x ∈ W.1) (U : X.affineOpens) (f a : Γ(X, U))
    (ha : ∀ W ∈ 𝒜, ∀ h : W.1 ≤ X.basicOpen f,
      (X.presheaf.map (homOfLE (h.trans (X.basicOpen_le f))).op).hom a ∈ k W) :
    ∃ m : ℕ, f ^ m * a ∈ glueIdeal 𝒜 k U := by sorry
