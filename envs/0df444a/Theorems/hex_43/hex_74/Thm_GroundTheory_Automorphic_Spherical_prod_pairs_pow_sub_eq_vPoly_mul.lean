-- Prove2me | Theorems.hex_43.hex_74.Thm_GroundTheory_Automorphic_Spherical_prod_pairs_pow_sub_eq_vPoly_mul
-- name    : GroundTheory.Automorphic.Spherical.prod_pairs_pow_sub_eq_vPoly_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:54.155215+00:00
-- url     : https://prove2.me/theorems/4374b5f6-a92c-5e1f-9f55-a92a10516a2c
-- title:
--   Spherical: prod pairs pow sub eq v Poly mul
-- statement:
--   The Spherical construction uses the prod pairs pow sub eq v Poly mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L255-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L255-L270

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.prod_pairs_pow_sub_eq_vPoly_mul (t : ℂ) (ht : t ≠ 1) (m : ℕ) :
    ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (t ^ i - t ^ (j + 1)) =
      vPoly m t * ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (t ^ i - t ^ j) := by sorry
