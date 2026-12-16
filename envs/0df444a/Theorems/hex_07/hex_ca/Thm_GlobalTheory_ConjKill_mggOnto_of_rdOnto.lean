-- Prove2me | Theorems.hex_07.hex_ca.Thm_GlobalTheory_ConjKill_mggOnto_of_rdOnto
-- name    : GlobalTheory.ConjKill.mggOnto_of_rdOnto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:25:17.769345+00:00
-- url     : https://prove2.me/theorems/07ca4349-dac4-5e55-99e1-f76901ff455e
-- title:
--   Conj Kill: mgg Onto of rd Onto
-- statement:
--   The Conj Kill construction uses the mgg Onto of rd Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/VanishingLowCoefficientReadingsSpanModels.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/VanishingLowCoefficientReadingsSpanModels.lean#L31-L48

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProofStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumCoefficientFunctionalLinearDegreeStatement
import Definitions.hex_a1.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumFunctionalKillsComplexCombinationsStatement
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormsVanishingLowCoeffSpannedByRationalStatement
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_VanishingLowCoefficientReadingsSpanModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
open GlobalTheory GlobalTheory.ConjKill
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ConjKill.mggOnto_of_rdOnto : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → ∀ (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), (j < D.R.m → DetectQ h.toLawsCore j ka CR Tt cc) → RdOnto h j ka → MggOnto h j CR Tt cc ka := by sorry
