-- Prove2me | Theorems.hex_04.hex_b6.Thm_LateralTheory_Q_SDetectCut_val_le
-- name    : LateralTheory.Q.SDetectCut.val_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:51:17.182758+00:00
-- url     : https://prove2.me/theorems/04b6a027-c5f4-4cf2-8909-7060806b7164
-- title:
--   SDetect Cut: val le
-- statement:
--   The SDetect Cut construction uses the val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L37-L39

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_17.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SDetectCut
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
omit [NumberField F]

theorem LateralTheory.Q.SDetectCut.val_le (B : ValuationSubring Ω) (x : 𝓞 F) : B.valuation (algebraMap F Ω (x : F)) ≤ 1 := by sorry
