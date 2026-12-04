-- Prove2me | Theorems.hex_0b.hex_98.Thm_Formalism_IndefR_Cx_cxPkg_spec
-- name    : Formalism.IndefR.Cx.cxPkg_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:36.032405+00:00
-- url     : https://prove2.me/theorems/0b98f991-3ba2-53ee-8800-2b417f2535fe
-- title:
--   Cx: cx Pkg spec
-- statement:
--   The Cx construction uses the cx Pkg spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxLemmas.lean#L530-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxLemmas.lean#L530-L535

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.Cx.cxPkg_spec {Bs : DefBase K} {A : DefAmb Bs} {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (X : CxData A)
    (Y : CxData.CxCol (fc := fc) X) (C CH : ℝ) (hL : X.CxLinks cr Y C CH) (hW : ∀ b, (lv (fc X.zs) b).WF) :
    (cxPkg cr X Y C CH hL hW).Zs = X.zs ∧ (cxPkg cr X Y C CH hL hW).core.base.toIndefData = X.data cr false ∧
      (cxPkg cr X Y C CH hL hW).core.cols.toIndefData = X.data cr true ∧
      (cxPkg cr X Y C CH hL hW).core.cols.col = X.colOf cr Y ∧ (cxPkg cr X Y C CH hL hW).core.base.μ = X.μ := by sorry
