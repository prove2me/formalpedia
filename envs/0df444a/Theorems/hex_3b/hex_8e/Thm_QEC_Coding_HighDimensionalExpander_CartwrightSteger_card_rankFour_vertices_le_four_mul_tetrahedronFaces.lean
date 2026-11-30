-- Prove2me | Theorems.hex_3b.hex_8e.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_card_rankFour_vertices_le_four_mul_tetrahedronFaces
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_rankFour_vertices_le_four_mul_tetrahedronFaces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:59:56.724596+00:00
-- url     : https://prove2.me/theorems/3b8e7eaf-5848-4646-9cc6-d2418ce3b2c4
-- title:
--   Cartwright Steger: card rank Four vertices le four mul tetrahedron Faces
-- statement:
--   The rank-four tetrahedron count controls the full vertex count.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1334-L1340
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1334-L1340

import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_98.hex_c1.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_ApartmentCompletion
import Definitions.hex_30.hex_11.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingQuotient
import Definitions.hex_97.hex_e2.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_CayleyClique
import Definitions.hex_a4.hex_bb.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_SimplicialChain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Definitions.hex_f6.hex_5c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_QuotientComplex
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Finset

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_rankFour_vertices_le_four_mul_tetrahedronFaces
    (P : BasePrime) (level : Nat) :
    Fintype.card (IndexFiniteGroup P .four level) ≤
      4 * Fintype.card
        (SimplicialChain.Face (lsvThreeDimensionalQuotient P level) 4) := by sorry
