-- Prove2me | Theorems.hex_23.hex_ed.Thm_Formalism_L2_Col_GSD_Ev_ip_tr_ev
-- name    : Formalism.L2.Col.GSD.Ev.ip_tr_ev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:15:00.63293+00:00
-- url     : https://prove2.me/theorems/23ed4e20-6524-598a-8274-1f112df9ae41
-- title:
--   Ev: ip tr ev
-- statement:
--   The Ev construction uses the ip tr ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L53-L61

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.ip_tr_ev (h : S.Ok) (g : S.G) {f : E.Y → ℂ} (hf : f ∈ Submodule.span ℂ (Set.range E.ev)) (x : S.V) :
    E.ip (E.tr g f) (E.ev (S.ρ g x)) = E.ip f (E.ev x) := by sorry
