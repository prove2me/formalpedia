-- Prove2me | Theorems.hex_23.hex_d3.Thm_GroundTheory_Automorphic_Spherical_isSatakeParameter_principalSeries
-- name    : GroundTheory.Automorphic.Spherical.isSatakeParameter_principalSeries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:34.094152+00:00
-- url     : https://prove2.me/theorems/23d37e65-a1ed-51ea-97d2-bfc79d7d09bf
-- title:
--   Spherical: is Satake Parameter principal Series
-- statement:
--   The Spherical construction uses the is Satake Parameter principal Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L211-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L211-L220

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
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.isSatakeParameter_principalSeries (z : Fin n → ℂˣ) :
    IsSatakeParameter (principalSeries F n (paramChar F z)) μ z := by sorry
