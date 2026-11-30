-- Prove2me | Theorems.hex_14.hex_f8.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_card_lsvQuotientComplex_faces_incidence_formula
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_lsvQuotientComplex_faces_incidence_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T18:36:29.167062+00:00
-- url     : https://prove2.me/theorems/14f8e620-75d7-4c64-be49-c66869dc1700
-- title:
--   Cartwright Steger: card lsv Quotient Complex faces incidence formula
-- statement:
--   Exact face-incidence formula for every selected finite LSV quotient,
--   with the global vertex factor written as the genuine lattice congruence
--   quotient.  This covers every face degree, not only the top-dimensional
--   chambers.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1450-L1477
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/QuotientComplex.lean#L1450-L1477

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

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.card_lsvQuotientComplex_faces_incidence_formula
    (P : BasePrime) (r : Rank) (level p : Nat) :
    p * Fintype.card
        (SimplicialChain.Face (lsvQuotientComplex P r level) p) =
      Nat.card
          (OrderSplitCartwrightStegerLattice P r ⧸
            OrderSplitCartwrightStegerCongruenceSubgroup P r level) *
        Fintype.card
          {σ : SimplicialChain.Face
              (lsvQuotientComplex P r level) p //
            1 ∈ σ.vertices} := by sorry
