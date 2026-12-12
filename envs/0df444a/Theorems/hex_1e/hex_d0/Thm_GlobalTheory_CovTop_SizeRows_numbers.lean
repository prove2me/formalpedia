-- Prove2me | Theorems.hex_1e.hex_d0.Thm_GlobalTheory_CovTop_SizeRows_numbers
-- name    : GlobalTheory.CovTop.SizeRows.numbers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:10:18.738237+00:00
-- url     : https://prove2.me/theorems/1ed02b32-df6d-5aff-90de-7c25a7e660a5
-- title:
--   Size Rows: numbers
-- statement:
--   The Size Rows construction uses the numbers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeBoundStatement.lean#L245-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeBoundStatement.lean#L245-L258

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_50.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchoredWeightIndefiniteLiftGaps
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBar
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictAntiOfStep
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1f.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_numbers
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.SizeRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)

theorem GlobalTheory.CovTop.SizeRows.numbers {f r l PP b : ℝ} (hf : 8 ≤ f) (hr : 2 ≤ r) (hl : 10 ≤ l) (hP : (f * r * l) ^ 12 ≤ PP) (hb : f * r * r * l ≤ b) :
    6400 * r ^ 2 ≤ PP ∧ 9 * (r * l) ≤ PP ∧ 100 ≤ PP ∧ 100 ≤ PP ^ 2 ∧ 16 ≤ f * r ∧ f * r * 20 ≤ b ∧ r ≤ f * r := by sorry
