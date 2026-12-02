-- Prove2me | Theorems.hex_39.hex_25.Thm_Formalism_L2_Forms_lam_tw
-- name    : Formalism.L2.Forms.lam_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:14:35.645171+00:00
-- url     : https://prove2.me/theorems/3925d954-9287-51b4-aca6-dd2aaf4a8e28
-- title:
--   Forms: lam tw
-- statement:
--   The Forms construction uses the lam tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTw.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTw.lean#L16-L28

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_d0.hex_b1.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCJoint
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTw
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
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Forms.lam_tw (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) (hj : j ≤ D.R.m) :
    (Tw.fm u μ).lam j = (D.fm u).lam j := by sorry
