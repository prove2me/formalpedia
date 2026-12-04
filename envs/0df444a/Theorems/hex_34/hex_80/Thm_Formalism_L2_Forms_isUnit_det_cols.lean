-- Prove2me | Theorems.hex_34.hex_80.Thm_Formalism_L2_Forms_isUnit_det_cols
-- name    : Formalism.L2.Forms.isUnit_det_cols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:16:38.954261+00:00
-- url     : https://prove2.me/theorems/34807603-34a0-51bc-9723-0fa07575771e
-- title:
--   Forms: is Unit det cols
-- statement:
--   The Forms construction uses the is Unit det cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L9-L42

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Matrix

theorem Formalism.L2.Forms.isUnit_det_cols {E : Type} [Field E] {N n : ℕ} (hN : n + 1 = N) (A : Matrix (Fin N) (Fin n) E) (z : Fin N → E)
    (hA : Function.Injective A.mulVec) (hz : ∀ x, A *ᵥ x ≠ z) :
    IsUnit (Matrix.of (fun a (b : Fin N) => if hb : (b : ℕ) < n then A a ⟨b, hb⟩ else z a)).det := by sorry
