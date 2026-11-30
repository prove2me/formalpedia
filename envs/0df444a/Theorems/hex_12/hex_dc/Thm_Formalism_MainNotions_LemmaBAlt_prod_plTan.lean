-- Prove2me | Theorems.hex_12.hex_dc.Thm_Formalism_MainNotions_LemmaBAlt_prod_plTan
-- name    : Formalism.MainNotions.LemmaBAlt.prod_plTan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:31:16.156717+00:00
-- url     : https://prove2.me/theorems/12dceefa-5016-43cf-b11b-fde14f1b566f
-- title:
--   Lemma BAlt: prod pl Tan
-- statement:
--   The Lemma BAlt construction uses the prod pl Tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L180-L188

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.prod_plTan (R : Type*) [CommRing R] {N r K : ℕ} (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
    (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)) (h1 : IsSt nu I') (h2 : IsSt ka I'') :
    ∏ c ∈ colRange (joinPT nu ka), plTanCol R (joinPT nu ka) c (joinI I' I'' c) =
      PsiPl R nu I' * PsiTan R ka I'' := by sorry
