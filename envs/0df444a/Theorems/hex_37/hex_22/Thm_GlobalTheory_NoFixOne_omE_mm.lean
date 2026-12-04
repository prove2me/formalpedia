-- Prove2me | Theorems.hex_37.hex_22.Thm_GlobalTheory_NoFixOne_omE_mm
-- name    : GlobalTheory.NoFixOne.omE_mm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:30.160424+00:00
-- url     : https://prove2.me/theorems/37228b96-9c54-5958-81bd-04091f8b8ee3
-- title:
--   No Fix One: om E mm
-- statement:
--   The No Fix One construction uses the om E mm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L129-L138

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

theorem GlobalTheory.NoFixOne.omE_mm (a b : Fin Q) (x : Fin R) (g : Pol P Q R S) :
    omE ((Sum.inr a : Ix P Q), (Sum.inl x : Ix R S)) (Sum.inr b, Sum.inl x) g =
      -(X (Sum.inr b, Sum.inl x) * pderiv (Sum.inr a, Sum.inl x) g) - (if a = b then (1/2 : ℂ) else 0) • g := by sorry
