-- Prove2me | Theorems.hex_45.hex_fc.Thm_Formalism_MainNotions_LemmaBAlt_glOpsE_X
-- name    : Formalism.MainNotions.LemmaBAlt.glOpsE_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:40.640306+00:00
-- url     : https://prove2.me/theorems/45fc9be7-fd26-5306-a838-c5f5bd76c300
-- title:
--   Lemma BAlt: gl Ops E X
-- statement:
--   The Lemma BAlt construction uses the gl Ops E X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L33-L46

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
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
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
open Classical

theorem Formalism.MainNotions.LemmaBAlt.glOpsE_X (a b : Fin m) (v : Fin N × Fin k) :
    glOpsE F LL S e a b (X v) =
      if v.1 ∈ S then (if LL.vec v.1 then (if v.2 = e b then X (v.1, e a) else 0)
        else (if v.2 = e a then -X (v.1, e b) else 0)) else 0 := by sorry
