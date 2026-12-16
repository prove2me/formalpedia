-- Prove2me | Theorems.hex_28.hex_fa.Thm_GlobalTheory_LevelFaithful_lev_mul_and_faithful
-- name    : GlobalTheory.LevelFaithful.lev_mul_and_faithful
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:16.398485+00:00
-- url     : https://prove2.me/theorems/28fa4b0f-f3d8-5321-bef5-9d92f74a605e
-- title:
--   Level Faithful: lev mul and faithful
-- statement:
--   The Level Faithful construction uses the lev mul and faithful property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionMulAndFaithfulFiniteGroup.lean#L206-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionMulAndFaithfulFiniteGroup.lean#L206-L246

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Definitions.hex_62.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeOfDatumImageStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeCompletionStatement
import Definitions.hex_0a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMulAndFaithfulFiniteGroup
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped Matrix TensorProduct Pointwise
open GlobalTheory.LevelFaithful
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.LevelFaithful.lev_mul_and_faithful : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz), More p → ∀ (r : TwoRuns p.T p.P.Gp) (h : RunsOk (fw2 p) r), OwnPin r → ∀ (i : Fin D.R.m), (∀ g g' : p.P.Gp, r.lev i (g * g') = r.lev i g * r.lev i g') ∧ ∀ g : p.P.Gp, r.lev i g = 1 → g = 1 := by sorry
