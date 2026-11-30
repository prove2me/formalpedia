-- Prove2me | Theorems.hex_43.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_chiX_apply
-- name    : Formalism.MainNotions.BridgeLemma.chiX_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:56:27.173797+00:00
-- url     : https://prove2.me/theorems/43fe9d9b-8228-48f4-83c6-97cc5bfa2b40
-- title:
--   Bridge Lemma: chi X apply
-- statement:
--   The Bridge Lemma construction uses the chi X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L97-L98

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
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
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
omit H

theorem Formalism.MainNotions.BridgeLemma.chiX_apply (p : HeightOneSpectrum (𝓞 F)) (x : E) (z : 𝓞 E) :
    chiX A p x z = (A p).psiE ((A p).ιE (x * (z : E))) := by sorry
