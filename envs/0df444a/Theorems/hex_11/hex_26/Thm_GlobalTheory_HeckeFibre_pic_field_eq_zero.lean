-- Prove2me | Theorems.hex_11.hex_26.Thm_GlobalTheory_HeckeFibre_pic_field_eq_zero
-- name    : GlobalTheory.HeckeFibre.pic_field_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:47:11.873479+00:00
-- url     : https://prove2.me/theorems/11261e2f-1623-58b4-9b1d-7dcb92223a7d
-- title:
--   Hecke Fibre: pic field eq zero
-- statement:
--   The Hecke Fibre construction uses the pic field eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeBundleTrivialGeometricFibre.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeBundleTrivialGeometricFibre.lean#L26-L31

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_1e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiextensionTrivialOfTranslateDifferenceTrivialStatement
import Definitions.hex_c6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtHeckePointWeilPairingOrthogonalStatement
import Definitions.hex_f4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeBundleTrivialGeometricFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFibre

theorem GlobalTheory.HeckeFibre.pic_field_eq_zero (K : Type) [Field K] (c : GlobalTheory.CechPic.Pic (Sp K)) : c = 0 := by sorry
