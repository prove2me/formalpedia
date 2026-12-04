-- Prove2me | Theorems.hex_48.hex_30.Thm_GlobalTheory_etaJ_eq_zero_of_untwisted
-- name    : GlobalTheory.etaJ_eq_zero_of_untwisted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:42.873697+00:00
-- url     : https://prove2.me/theorems/48307828-ec79-52f9-8ded-2ea12d71ab01
-- title:
--   Global Theory: eta J eq zero of untwisted
-- statement:
--   The Global Theory construction uses the eta J eq zero of untwisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaJEqZeroOfUntwisted.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaJEqZeroOfUntwisted.lean#L9-L13

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_c1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormLengthEqDefiniteFamilyStatement
import Definitions.hex_8f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLocalCongruenceLengthEqRationalLengthStatement
import Definitions.hex_72.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaJEqZeroOfUntwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
open GlobalTheory

theorem GlobalTheory.etaJ_eq_zero_of_untwisted (D : D7) (j : ℕ) (w : D.what₂.places.Pl) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hw : D.what₂.muAt w = D.what₂.mu0) : D.what₂.etaJ j w = 0 := by sorry
