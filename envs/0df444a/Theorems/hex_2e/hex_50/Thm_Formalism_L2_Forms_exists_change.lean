-- Prove2me | Theorems.hex_2e.hex_50.Thm_Formalism_L2_Forms_exists_change
-- name    : Formalism.L2.Forms.exists_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:09:41.389683+00:00
-- url     : https://prove2.me/theorems/2e507639-b6c3-5afd-91ac-033ef42a6f05
-- title:
--   Forms: exists change
-- statement:
--   The Forms construction uses the exists change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L9-L13

import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix

theorem Formalism.L2.Forms.exists_change {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ)
    (M M' : ι → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det) (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (hP : P ∈ CSpan lam) : ∃ Q ∈ CSpan lam, fnOf G s M' P = fnOf G s M Q := by sorry
