-- Prove2me | Theorems.hex_3b.hex_77.Thm_RefractedLevy2010_Bridges_levyCharacteristicContinuity
-- name    : RefractedLevy2010.Bridges.levyCharacteristicContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:13:52.703485+00:00
-- url     : https://prove2.me/theorems/3b7756ce-d8fd-5fce-93ed-ab252e65ef93
-- title:
--   Continuity and normalisation of the exact Lévy characteristic exponent
-- statement:
--   Add the continuous Gaussian and drift terms to the continuous compensated jump integral; the integrand vanishes at zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyCharacteristicContinuity (T : LevyKhintchineTriple) :
    Continuous (Kyprianou.Ch01.levyTripleExponent T) ∧ Kyprianou.Ch01.levyTripleExponent T 0 = 0  := by sorry
