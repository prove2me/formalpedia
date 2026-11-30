-- Prove2me | Theorems.hex_2b.hex_f3.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_star_fam
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.star_fam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:56:34.355977+00:00
-- url     : https://prove2.me/theorems/2bf34489-5372-58ab-8800-f82fd5a1a2c4
-- title:
--   St: star fam
-- statement:
--   The St construction uses the star fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarFam.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarFam.lean#L11-L36

import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
import Definitions.hex_b7.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St

theorem Formalism.MainNotions.AuxBlock8.Pf.St.star_fam {eps : ℝ} (Fm : FamP eps) (K : Consts) (hK : K.Nonneg) (C31 Ce Cm : ℝ) (hC31 : 0 < C31) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C ≥ C0, ∀ (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i))
      (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i)), AdmFam Fm K X Y C31 Ce Cm →
      ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, StarAll (X x i) K C ((Fm.L x i).sc.b ^ (x ^ (-(eps / 2)))) := by sorry
