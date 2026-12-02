-- Prove2me | Theorems.hex_1c.hex_cf.Thm_Formalism_L2_Forms_TwFormsTied_Fi_zero
-- name    : Formalism.L2.Forms.TwFormsTied.Fi_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:28:15.566304+00:00
-- url     : https://prove2.me/theorems/1ccff18a-4e05-57ea-9311-38923a2439e8
-- title:
--   Tw Forms Tied: Fi zero
-- statement:
--   The Tw Forms Tied construction uses the Fi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwAll.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwAll.lean#L13-L16

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_38.hex_90.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJ
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2 Formalism.L2.Forms
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}

theorem Formalism.L2.Forms.TwFormsTied.Fi_zero {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {F : ∀ u, FormsTied D u} (W : TwFormsTied D Tw T F)
    (u : D.what₂.Word) (μ : D.what₂.Tup) :
    (Tw.fm u μ).Fi 0 = ((D.fm u).Fi 0).map (D.e0Tw u μ : _ →ₗ[ℂ] _) := by sorry
