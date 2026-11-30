-- Prove2me | Theorems.hex_48.hex_37.Thm_Formalism_L2_Forms_isUnit_det_atInf
-- name    : Formalism.L2.Forms.isUnit_det_atInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:27:14.218132+00:00
-- url     : https://prove2.me/theorems/483735ab-0370-5a6a-9c16-0765fe27e44e
-- title:
--   Forms: is Unit det at Inf
-- statement:
--   The Forms construction uses the is Unit det at Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L29-L35

import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
variable {ι : Type} [Fintype ι] {n : ℕ} {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {E : Type} [Field E]

theorem Formalism.L2.Forms.isUnit_det_atInf (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (τ : ι) :
    IsUnit (atInf emb (γ : Matrix (Fin n) (Fin n) E) τ).det := by sorry
