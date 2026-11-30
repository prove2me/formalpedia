-- Prove2me | Theorems.hex_0e.hex_70.Thm_GlobalTheory_RayGen_valued_lt_one_of_mem
-- name    : GlobalTheory.RayGen.valued_lt_one_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:56.031378+00:00
-- url     : https://prove2.me/theorems/0e704b0a-f1e3-4fdd-adfe-0e6d8761421d
-- title:
--   Ray Gen: valued lt one of mem
-- statement:
--   The Ray Gen construction uses the valued lt one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDiagMulRayMulUnif.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDiagMulRayMulUnif.lean#L65-L70

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_65.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipB
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_2a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDiagMulRayMulUnif
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory GlobalTheory.RayGen
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayGen.valued_lt_one_of_mem (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ∈ v.asIdeal) :
    Valued.v (algebraMap K (v.adicCompletion K) (x : K)) < 1 := by sorry
