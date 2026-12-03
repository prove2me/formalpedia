-- Prove2me | Theorems.hex_44.hex_5d.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_unramifiedChar_eq
-- name    : GroundTheory.Automorphic.Spherical.sphericalCharacter_unramifiedChar_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:01.524893+00:00
-- url     : https://prove2.me/theorems/445d3bcb-a70e-56fe-bd12-f1dcee79aed5
-- title:
--   Spherical: spherical Character unramified Char eq
-- statement:
--   The Spherical construction uses the spherical Character unramified Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L100-L104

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

theorem GroundTheory.Automorphic.Spherical.sphericalCharacter_unramifiedChar_eq (w : Fin n → ℂˣ)
    (h : SphericalHecke μ (F := F) (n := n)) :
    sphericalCharacter μ (isUnramified_unramifiedChar (F := F) w) h =
      evalAt (w * (halfPoint F n)⁻¹) (satakeTransform μ h) := by sorry
