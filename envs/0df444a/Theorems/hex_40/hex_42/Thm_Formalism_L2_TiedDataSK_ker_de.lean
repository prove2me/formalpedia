-- Prove2me | Theorems.hex_40.hex_42.Thm_Formalism_L2_TiedDataSK_ker_de
-- name    : Formalism.L2.TiedDataSK.ker_de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:37.334444+00:00
-- url     : https://prove2.me/theorems/4042739d-f1ae-55ec-82e2-ee4e115dd8e1
-- title:
--   Tied Data SK: ker de
-- statement:
--   The Tied Data SK construction uses the ker de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSK.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSK.lean#L42-L48

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}

theorem Formalism.L2.TiedDataSK.ker_de {ex : Extra D L hT Gi Gl K Y cX} (T : TiedDataSK ex) (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ)
    (hi : i ≤ D.R.m) (y : (D.chTw u μ).Y i) (τ : D.what₂.Tau) :
    (D.chTw u μ).de i y τ = Forms.embT D τ (T.crd u i hi).1.det * ((Forms.twYS T.tw.ch T.cols.forms u μ i hi y).1 τ).det := by sorry
