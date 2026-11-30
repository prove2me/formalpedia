-- Prove2me | Theorems.hex_40.hex_f4.Thm_GroundTheory_Automorphic_Spherical_domLE_cartanType
-- name    : GroundTheory.Automorphic.Spherical.domLE_cartanType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.186275+00:00
-- url     : https://prove2.me/theorems/40f42cdb-4623-5f1b-b9fd-6dbd26cd0ae8
-- title:
--   Spherical: dom LE cartan Type
-- statement:
--   The Spherical construction uses the dom LE cartan Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L47-L48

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

theorem GroundTheory.Automorphic.Spherical.domLE_cartanType (g : GL (Fin n) F) : DomLE (iwasawaExponent F n g) (cartanType F n g) := by sorry
