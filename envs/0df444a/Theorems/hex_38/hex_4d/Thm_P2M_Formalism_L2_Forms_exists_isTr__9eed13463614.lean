-- Prove2me | Theorems.hex_38.hex_4d.Thm_P2M_Formalism_L2_Forms_exists_isTr__9eed13463614
-- name    : P2M_Formalism_L2_Forms_exists_isTr__9eed13463614
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:38:55.819801+00:00
-- url     : https://prove2.me/theorems/384d5141-968c-5756-aef1-daa184feb5bf
-- title:
--   P2 M Formalism L2 Forms exists is Tr  9eed13463614: P2 M Formalism L2 Forms exists is Tr  9eed13463614
-- statement:
--   The P2 M Formalism L2 Forms exists is Tr  9eed13463614 construction uses the P2 M Formalism L2 Forms exists is Tr  9eed13463614 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L43-L48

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

theorem P2M_Formalism_L2_Forms_exists_isTr__9eed13463614 (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (y : Frames G) :
    ∃ y' : Frames G, IsTr (atInf emb (γ : Matrix (Fin n) (Fin n) E)) y' y := by sorry

alias «Formalism».«L2».«Forms».«exists_isTr'» := P2M_Formalism_L2_Forms_exists_isTr__9eed13463614
