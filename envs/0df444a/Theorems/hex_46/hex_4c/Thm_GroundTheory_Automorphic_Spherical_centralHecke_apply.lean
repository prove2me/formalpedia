-- Prove2me | Theorems.hex_46.hex_4c.Thm_GroundTheory_Automorphic_Spherical_centralHecke_apply
-- name    : GroundTheory.Automorphic.Spherical.centralHecke_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:09:44.00057+00:00
-- url     : https://prove2.me/theorems/464c1cfe-bce3-5074-9a96-a8979ac9755d
-- title:
--   Spherical: central Hecke apply
-- statement:
--   The Spherical construction uses the central Hecke apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L226-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L226-L228

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.centralHecke_apply (g : GL (Fin n) F) :
    (centralHecke μ (F := F) (n := n) : HeckeAlgebra μ) g =
      (centralSet F n).indicator (fun _ => (1 : ℂ)) g := by sorry
