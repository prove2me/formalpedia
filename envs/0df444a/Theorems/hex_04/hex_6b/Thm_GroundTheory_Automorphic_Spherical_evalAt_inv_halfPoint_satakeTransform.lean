-- Prove2me | Theorems.hex_04.hex_6b.Thm_GroundTheory_Automorphic_Spherical_evalAt_inv_halfPoint_satakeTransform
-- name    : GroundTheory.Automorphic.Spherical.evalAt_inv_halfPoint_satakeTransform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:26.896067+00:00
-- url     : https://prove2.me/theorems/046b8250-08e7-58bc-8774-f7aa31664f03
-- title:
--   Spherical: eval At inv half Point satake Transform
-- statement:
--   The Spherical construction uses the eval At inv half Point satake Transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L222-L228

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

theorem GroundTheory.Automorphic.Spherical.evalAt_inv_halfPoint_satakeTransform (h : SphericalHecke μ (F := F) (n := n)) :
    evalAt (halfPoint F n)⁻¹ (satakeTransform μ h) = ∫ g, (h : HeckeAlgebra μ) g ∂μ := by sorry
