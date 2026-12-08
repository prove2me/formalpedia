-- Prove2me | Theorems.hex_1d.hex_55.Thm_Formalism_L2_Col_GSD_Ev_ev_avg
-- name    : Formalism.L2.Col.GSD.Ev.ev_avg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T05:44:44.444878+00:00
-- url     : https://prove2.me/theorems/1d55f97d-fc16-5d67-aab1-42137457e759
-- title:
--   Ev: ev avg
-- statement:
--   The Ev construction uses the ev avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L59-L68

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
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

theorem Formalism.L2.Col.GSD.Ev.ev_avg (h : S.Ok) (c : S.Cl) (v : S.V) :
    letI := h.fintypeStab (S.outSec.rep c)
    E.ev (avg h c v) = ((Fintype.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℂ)⁻¹) •
      ∑ γ : MulAction.stabilizer S.G (S.outSec.rep c), E.tr (γ : S.G) (E.ev v) := by sorry
