-- Prove2me | Theorems.hex_02.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGeneric_iff_res_70772fdc882e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGeneric_iff_res_70772fdc882e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:56:45.568803+00:00
-- url     : https://prove2.me/theorems/0266e66a-48d0-46f0-89ed-f8a6d94ff98e
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degree Generic iff res 70772fdc882e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degree Generic if
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degree Generic iff res 70772fdc882e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degree Generic iff res 70772fdc882e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L61-L64

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGeneric_iff_res_70772fdc882e (hR : ResComps.Statement) :
    GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement ↔ DegreeGenericRes.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«DegreeGeneric».«iff_res» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGeneric_iff_res_70772fdc882e
