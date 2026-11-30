-- Prove2me | Theorems.hex_22.hex_a5.Thm_Formalism_L2_Forms_ValTied_exists_isON
-- name    : Formalism.L2.Forms.ValTied.exists_isON
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:47:07.522242+00:00
-- url     : https://prove2.me/theorems/22a555b3-f4f2-4c4c-9033-ce2f20bc20b7
-- title:
--   Val Tied: exists is ON
-- statement:
--   The Val Tied construction uses the exists is ON property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L68-L72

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

theorem Formalism.L2.Forms.ValTied.exists_isON {D : D7} {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {i : ℕ} {hi : i ≤ D.R.m}
    {K : ClsTied u i hi} (W : ValTied u eV i hi K)
    (hc : ∀ τ x, embT D τ (sigD D x) = starRingEnd ℂ (embT D τ x)) : ∃ o : Fr D i hi, o.IsON := by sorry
