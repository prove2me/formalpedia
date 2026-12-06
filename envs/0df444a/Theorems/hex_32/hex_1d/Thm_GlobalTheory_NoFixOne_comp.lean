-- Prove2me | Theorems.hex_32.hex_1d.Thm_GlobalTheory_NoFixOne_comp
-- name    : GlobalTheory.NoFixOne.comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:11:03.032389+00:00
-- url     : https://prove2.me/theorems/321d4ea7-7516-5bc3-bb36-ad5b5e782d82
-- title:
--   No Fix One: comp
-- statement:
--   The No Fix One construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L196-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L196-L237

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem GlobalTheory.NoFixOne.comp (pt : Ix P Q × Ix R S → ℂ) (v u : Fin Q → ℂ) (g : Pol P Q R S)
    (hv : ∀ x : Fin S, ∑ a, v a * pt (Sum.inr a, Sum.inr x) = 0) (huv : ∑ a, v a * u a = 1) :
    aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) (fockAct1 P Q R S (Yv v u) g) =
      Polynomial.C (((S : ℂ) - R) / 2) * aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) g
      - Polynomial.X * Polynomial.derivative
          (aeval (path pt v (fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x))) g) := by sorry
