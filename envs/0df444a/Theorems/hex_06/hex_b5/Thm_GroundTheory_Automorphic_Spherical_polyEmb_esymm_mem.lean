-- Prove2me | Theorems.hex_06.hex_b5.Thm_GroundTheory_Automorphic_Spherical_polyEmb_esymm_mem
-- name    : GroundTheory.Automorphic.Spherical.polyEmb_esymm_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:00.503407+00:00
-- url     : https://prove2.me/theorems/06b569dd-0abf-535f-bc07-68de4002a497
-- title:
--   Spherical: poly Emb esymm mem
-- statement:
--   The Spherical construction uses the poly Emb esymm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L28-L30

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.polyEmb_esymm_mem (k : ℕ) :
    polyEmb n (MvPolynomial.esymm (Fin n) ℂ k) ∈ symmetricLaurent n := by sorry
