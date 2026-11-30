-- Prove2me | Theorems.hex_0e.hex_e6.Thm_Formalism_MainNotions_J_family_dyadic_order_consequences
-- name    : Formalism.MainNotions.J.family_dyadic_order_consequences
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:08:03.507717+00:00
-- url     : https://prove2.me/theorems/0ee62a67-50fe-520a-8a90-1447ae3f842a
-- title:
--   J: family dyadic order consequences
-- statement:
--   The J construction uses the family dyadic order consequences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLc.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLc.lean#L51-L53

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.J.family_dyadic_order_consequences {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ)
    (h : ∀ x (i : Fm.Ix x), UnusedSlot33.Conclusion4 (Fm.D x i) C) : LocalQuadraticParts.SmallOrderPrimeBoundsFamily Fm := by sorry
