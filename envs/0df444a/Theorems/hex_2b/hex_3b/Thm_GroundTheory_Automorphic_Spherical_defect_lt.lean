-- Prove2me | Theorems.hex_2b.hex_3b.Thm_GroundTheory_Automorphic_Spherical_defect_lt
-- name    : GroundTheory.Automorphic.Spherical.defect_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:21.234216+00:00
-- url     : https://prove2.me/theorems/2b3b1960-9281-5836-afab-5eb04e662f9e
-- title:
--   Spherical: defect lt
-- statement:
--   The Spherical construction uses the defect lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L83-L100

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.defect_lt {l ν : Fin n → ℤ} (h : DomLE l ν) (hne : l ≠ ν) : defect l < defect ν := by sorry
