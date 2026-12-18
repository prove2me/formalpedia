-- Prove2me | Theorems.hex_0b.hex_06.Thm_GlobalTheory_RefSum_sumPt_of_sizes
-- name    : GlobalTheory.RefSum.sumPt_of_sizes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:36:00.530027+00:00
-- url     : https://prove2.me/theorems/0b063efa-74a1-5f7f-9987-cebd7a88a0ea
-- title:
--   Ref Sum: sum Pt of sizes
-- statement:
--   The Ref Sum construction uses the sum Pt of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfWeightNumerical.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfWeightNumerical.lean#L101-L105

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedPrimeLogSumOscillationBoundLeStatement
import Definitions.hex_c3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLeBoundEveryPrimeStatement
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsBigSmallFactorBoundsStatement
import Definitions.hex_9e.hex_37.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_SmallVdSum
import Definitions.hex_f0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwo
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumerical
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FactorDepth GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.RefSum

theorem GlobalTheory.RefSum.sumPt_of_sizes : WtPt → NumPt → SumPt := by sorry
