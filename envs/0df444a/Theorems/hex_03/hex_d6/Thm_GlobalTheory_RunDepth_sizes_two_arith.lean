-- Prove2me | Theorems.hex_03.hex_d6.Thm_GlobalTheory_RunDepth_sizes_two_arith
-- name    : GlobalTheory.RunDepth.sizes_two_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:42:39.558123+00:00
-- url     : https://prove2.me/theorems/03d67fd9-6309-5bc0-b2a9-fd497577e7f2
-- title:
--   Run Depth: sizes two arith
-- statement:
--   The Run Depth construction uses the sizes two arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SizesBoundAtTwoFirstRowsWeights.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SizesBoundAtTwoFirstRowsWeights.lean#L20-L36

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRowsStatement
import Definitions.hex_c2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizesStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CloudSizesBetweenZeroAndTwiceBStatement
import Definitions.hex_6b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqFStatement
import Definitions.hex_e8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegreeStatement
import Definitions.hex_34.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SizesBoundAtTwoFirstRowsWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
open GlobalTheory GlobalTheory.RunDepth

theorem GlobalTheory.RunDepth.sizes_two_arith (T f q m v A S C b Sc η : ℝ) (hf : 0 ≤ f) (hq : 0 ≤ q) (hqm : q ≤ m) (hv : 0 ≤ v)
    (hC : 1 ≤ C) (hb : 0 ≤ b) (hSc : 0 ≤ Sc) (hη : 0 ≤ η) (hA : T * A = 2 * b + Sc) (hS : T * S ≤ f * η) :
    T * (f * q * (1 + v / 2) * A + q * S) ≤ C * m * (2 + v) * (2 * f * b + f * (Sc + η)) := by sorry
