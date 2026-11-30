-- Prove2me | Theorems.hex_0a.hex_e8.Thm_GroundTheory_Automorphic_Spherical_coeff_normalize
-- name    : GroundTheory.Automorphic.Spherical.coeff_normalize
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:25:23.110584+00:00
-- url     : https://prove2.me/theorems/0ae89128-d955-5e81-9710-523ffb27ac8b
-- title:
--   Spherical: coeff normalize
-- statement:
--   The Spherical construction uses the coeff normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeNormalized.lean#L143-L155

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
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
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.coeff_normalize (p : LaurentRing n) (l : Fin n → ℤ) :
    (normalize F n p).coeff l = halfModulus F l * p.coeff l := by sorry
