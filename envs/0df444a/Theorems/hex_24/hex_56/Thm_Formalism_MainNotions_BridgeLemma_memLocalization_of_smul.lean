-- Prove2me | Theorems.hex_24.hex_56.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_smul
-- name    : Formalism.MainNotions.BridgeLemma.memLocalization_of_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:57:58.612671+00:00
-- url     : https://prove2.me/theorems/245626cd-2d9e-5698-92b3-95e96ee55575
-- title:
--   Bridge Lemma: mem Localization of smul
-- statement:
--   The Bridge Lemma construction uses the mem Localization of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L350-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L350-L355

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}

theorem Formalism.MainNotions.BridgeLemma.memLocalization_of_smul {I : FractionalIdeal (𝓞 E)⁰ E} {a : 𝓞 F} (ha : a ∉ p.asIdeal) {x : E}
    (h : atP p I (algebraMap F E (a : F) * x)) : atP p I x := by sorry
