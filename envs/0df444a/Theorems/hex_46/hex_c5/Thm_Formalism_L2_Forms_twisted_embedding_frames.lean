-- Prove2me | Theorems.hex_46.hex_c5.Thm_Formalism_L2_Forms_twisted_embedding_frames
-- name    : Formalism.L2.Forms.twisted_embedding_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:28:14.955913+00:00
-- url     : https://prove2.me/theorems/46c51fc6-458b-5dc2-8143-caf69d136505
-- title:
--   Forms: twisted embedding frames
-- statement:
--   The Forms construction uses the twisted embedding frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwAll.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwAll.lean#L23-L27

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_38.hex_90.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJ
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.Forms.twisted_embedding_frames (Tw : TwForms D) (T : Formalism.L2.Herm.TwChTied D inQ) (F : ∀ u, FormsTied D u) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) (z : Fr D 0 (Nat.zero_le _)) :
    (Tw.fm u μ).emb 0 (Tw.e0 u μ x) (T.eCls0 u μ c) ((twY T F u μ 0 (Nat.zero_le _)).symm z) =
      (D.fm u).emb 0 x c (((F u).val 0 (Nat.zero_le _)).eY.symm z) := by sorry
