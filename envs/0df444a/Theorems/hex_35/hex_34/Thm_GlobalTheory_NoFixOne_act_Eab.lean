-- Prove2me | Theorems.hex_35.hex_34.Thm_GlobalTheory_NoFixOne_act_Eab
-- name    : GlobalTheory.NoFixOne.act_Eab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:28.015632+00:00
-- url     : https://prove2.me/theorems/353481bf-edd9-5338-8c11-02fadce317f2
-- title:
--   No Fix One: act Eab
-- statement:
--   The No Fix One construction uses the act Eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L140-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L140-L151

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}

theorem GlobalTheory.NoFixOne.act_Eab (a b : Fin Q) (g : Pol P Q R S) :
    fockAct1 P Q R S (Eab (Sum.inr a : Ix P Q) (Sum.inr b)) g =
      (∑ x : Fin S, X (Sum.inr a, Sum.inr x) * pderiv (Sum.inr b, Sum.inr x) g)
      - (∑ x : Fin R, X (Sum.inr b, Sum.inl x) * pderiv (Sum.inr a, Sum.inl x) g)
      + (if a = b then (((S : ℂ) - R) / 2) else 0) • g := by sorry
