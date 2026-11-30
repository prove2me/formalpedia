-- Prove2me | Theorems.hex_48.hex_57.Thm_P2M_PI_TermsAtPtFiniteW_LeviW_alg__bcc5c066d527
-- name    : P2M_PI_TermsAtPtFiniteW_LeviW_alg__bcc5c066d527
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:47.917599+00:00
-- url     : https://prove2.me/theorems/4857fe86-75bc-5c3b-ac47-86faebdd3149
-- title:
--   P2 M PI Terms At Pt Finite W Levi W alg  bcc5c066d527: P2 M PI Terms At Pt Finite W Levi W alg  bcc5c066d527
-- statement:
--   The P2 M PI Terms At Pt Finite W Levi W alg  bcc5c066d527 construction uses the P2 M PI Terms At Pt Finite W Levi W alg  bcc5c066d527 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameL.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameL.lean#L58-L68

import Mathlib
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.LeviW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V) (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)

theorem P2M_PI_TermsAtPtFiniteW_LeviW_alg__bcc5c066d527 (p q : Fin r → E) (u w : Matrix (Fin r) (Fin r) E)
    (h : ∀ a b, ∑ c, u c a * w c b = if a = b then 1 else 0) :
    ∑ a, p a * ∑ c, u c a * ∑ b, q b * w c b = ∑ a, p a * q a := by sorry

alias «PI».«TermsAtPtFiniteW».«LeviW».«algδ» := P2M_PI_TermsAtPtFiniteW_LeviW_alg__bcc5c066d527
