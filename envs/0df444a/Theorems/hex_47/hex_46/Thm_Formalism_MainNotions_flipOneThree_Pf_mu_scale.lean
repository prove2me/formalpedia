-- Prove2me | Theorems.hex_47.hex_46.Thm_Formalism_MainNotions_flipOneThree_Pf_mu_scale
-- name    : Formalism.MainNotions.flipOneThree.Pf.mu_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:34.291142+00:00
-- url     : https://prove2.me/theorems/47464128-ff0b-5396-b4ad-3cb8d562d7ca
-- title:
--   Pf: mu scale
-- statement:
--   The Pf construction uses the mu scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L63-L69

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]

theorem Formalism.MainNotions.flipOneThree.Pf.mu_scale (μ : V₁ →ₗ[Kf] V₂ →ₗ[Kf] V) {a b : Kf} {M : Submodule O V₁} {N : Submodule O V₂} {F : V₁} {r : V₂}
    (hF : F ∈ scale a M) (hr : r ∈ scale b N) : μ F r ∈ scale (a * b) (Pr μ M N) := by sorry
