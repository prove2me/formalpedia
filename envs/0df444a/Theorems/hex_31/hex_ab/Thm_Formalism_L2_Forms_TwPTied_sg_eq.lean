-- Prove2me | Theorems.hex_31.hex_ab.Thm_Formalism_L2_Forms_TwPTied_sg_eq
-- name    : Formalism.L2.Forms.TwPTied.sg_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:36:45.020349+00:00
-- url     : https://prove2.me/theorems/31abde93-9b39-514d-88ca-8cd0700b9cdd
-- title:
--   Tw PTied: sg eq
-- statement:
--   The Tw PTied construction uses the sg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwP.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwP.lean#L73-L86

import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen
import Definitions.hex_98.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwP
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
open scoped TensorProduct
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}

theorem Formalism.L2.Forms.TwPTied.sg_eq {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {F : ∀ u, FormsTied D u} {W : TwFormsTied D Tw T F}
    {Lv : TwistedLevelData W} (P : TwPTied Lv) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) :
    (Tw.fm u μ).sg = (D.fm u).sg := by sorry
