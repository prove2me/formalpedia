-- Prove2me | Theorems.hex_00.hex_db.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mEps
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_mEps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:02:44.005201+00:00
-- url     : https://prove2.me/theorems/00db114f-bcc3-59bb-b64c-1e98084c6a61
-- title:
--   Pf: ycond m Eps
-- statement:
--   The Pf construction uses the ycond m Eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L80-L104

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {s r : ℕ}
variable {K : Type} [Field K] [CharZero K] [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_mEps (LL : ChainLetters (2 * s + 1)) (J : ℕ) (hE : ∀ i : Fin s, LL.vec (chE i) = false)
    (ez ey : Fin s → Fin r → ℕ) (ax : Fin r → ℕ) :
    mEps K ez ey ax ∈ YCond K (r := r) LL J
      (((∑ i, ((∑ c, ez i c : ℕ) : ℤ) * (vWt LL J (chW i) : ℤ)) + ((∑ c, ax c : ℕ) : ℤ) * (vWt LL J (chU s) : ℤ) : ℤ) : WithTop ℤ) := by sorry
