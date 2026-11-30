-- Prove2me | Theorems.hex_28.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_mul
-- name    : Formalism.MainNotions.BridgeLemma.memLocalization_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:08:24.584262+00:00
-- url     : https://prove2.me/theorems/281be54d-89fc-44a0-9449-f32c2ede7192
-- title:
--   Bridge Lemma: mem Localization mul
-- statement:
--   The Bridge Lemma construction uses the mem Localization mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L339-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L339-L348

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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

theorem Formalism.MainNotions.BridgeLemma.memLocalization_mul {I J : FractionalIdeal (𝓞 E)⁰ E} {x y : E} (hx : atP p I x) (hy : atP p J y) : atP p (I * J) (x * y) := by sorry
