-- Prove2me | Theorems.hex_05.hex_cd.Thm_GlobalTheory_LvT_Built_BarPass_ev_smul
-- name    : GlobalTheory.LvT.Built.BarPass.ev_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:21.845084+00:00
-- url     : https://prove2.me/theorems/05cd4ad2-ab2b-5cbf-800d-dee515e7698a
-- title:
--   Bar Pass: ev smul
-- statement:
--   The Bar Pass construction uses the ev smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugatePrimeBoundPointKernelOfCoefficientKerne.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugatePrimeBoundPointKernelOfCoefficientKerne.lean#L30-L31

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.BarPass
variable {D : D7} {u : D.what₂.Word}
variable {B : Built.Dat D u} {i : ℕ}

theorem GlobalTheory.LvT.Built.BarPass.ev_smul (c : D.what₂.LL) (F : B.V i) : B.ev i (c • F) = D.what₂.embLL c • B.ev i F := by sorry
