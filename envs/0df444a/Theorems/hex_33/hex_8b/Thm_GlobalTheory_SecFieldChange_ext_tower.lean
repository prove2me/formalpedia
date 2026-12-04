-- Prove2me | Theorems.hex_33.hex_8b.Thm_GlobalTheory_SecFieldChange_ext_tower
-- name    : GlobalTheory.SecFieldChange.ext_tower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:46:03.984499+00:00
-- url     : https://prove2.me/theorems/338b0db0-926d-5b6e-b0bb-68d4752434cd
-- title:
--   Sec Field Change: ext tower
-- statement:
--   The Sec Field Change construction uses the ext tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/SectionBaseChangeOfBasis.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/SectionBaseChangeOfBasis.lean#L65-L66

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.SecFieldChange
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map
  map_cancel frBor_map hasBC_of)
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]

theorem GlobalTheory.SecFieldChange.ext_tower (x : K) : algebraMap K' (Ext K K' R) (algebraMap K K' x) = algebraMap K (Ext K K' R) x := by sorry
