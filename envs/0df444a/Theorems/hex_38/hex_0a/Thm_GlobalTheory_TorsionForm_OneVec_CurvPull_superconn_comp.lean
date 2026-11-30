-- Prove2me | Theorems.hex_38.hex_0a.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_superconn_comp
-- name    : GlobalTheory.TorsionForm.OneVec.CurvPull.superconn_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:24:56.934926+00:00
-- url     : https://prove2.me/theorems/380a34c6-f10f-5e71-b6cd-1290a9ddf6f2
-- title:
--   Curv Pull: superconn comp
-- statement:
--   The Curv Pull construction uses the superconn comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L403-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L403-L432

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.OneVec.CurvPull.superconn_comp {n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (a : Fin n → ℂ) (L : Ext (n + n + g) →L[ℂ] Ext (1 + 1 + g)) (ε : ℂ) (hε : ε * ε = 1)
    (hdt : ∀ i x, a i • wedge (dt g (0 : Fin 1)) (L x) = ε • L (wedge (dt g i) x))
    (hdtb : ∀ i x, star (a i) • wedge (dtb g (0 : Fin 1)) (L x) = ε • L (wedge (dtb g i) x))
    (hzw : ∀ c x, wedge (dzb 1 c) (L x) = ε • L (wedge (dzb n c) x))
    (hzc : ∀ c x, contr (dzb 1 c) (L x) = ε • L (contr (dzb n c) x))
    (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) (hs : DifferentiableAt ℝ s P) :
    superconn τ h ![∑ i, a i • β i] u (fun Q => L (s Q)) P = ε • L (superconn τ h β u s P) := by sorry
