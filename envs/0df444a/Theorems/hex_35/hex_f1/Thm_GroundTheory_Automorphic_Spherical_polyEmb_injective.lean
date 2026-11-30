-- Prove2me | Theorems.hex_35.hex_f1.Thm_GroundTheory_Automorphic_Spherical_polyEmb_injective
-- name    : GroundTheory.Automorphic.Spherical.polyEmb_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:33:59.663185+00:00
-- url     : https://prove2.me/theorems/35f14876-e755-4eee-9c85-ab70e7bbfabf
-- title:
--   Spherical: poly Emb injective
-- statement:
--   The Spherical construction uses the poly Emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeSymmetric.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeSymmetric.lean#L106-L107

import Mathlib
import Definitions.hex_a2.hex_c8.Def_GroundTheory_AutomorphicForms_SphericalLaurent
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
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
open AddMonoidAlgebra MvPolynomial
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.polyEmb_injective : Function.Injective (polyEmb n) := by sorry
