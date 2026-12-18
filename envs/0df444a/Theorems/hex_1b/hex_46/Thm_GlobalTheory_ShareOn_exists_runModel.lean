-- Prove2me | Theorems.hex_1b.hex_46.Thm_GlobalTheory_ShareOn_exists_runModel
-- name    : GlobalTheory.ShareOn.exists_runModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:29:24.623261+00:00
-- url     : https://prove2.me/theorems/1b462850-fafd-536a-b929-0e4c902f279f
-- title:
--   Share On: exists run Model
-- statement:
--   The Share On construction uses the exists run Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRunModel.lean#L26-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRunModel.lean#L26-L91

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_5f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatPIffMulVec
import Definitions.hex_df.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationComponentsShareCmDataStatement
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationCharacterTrivialArithmeticGStatement
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservedByComponentStabilizerStatement
import Definitions.hex_ab.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGroupTransportUniformisationComponentStatement
import Definitions.hex_6c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRunModel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open GlobalTheory GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.ShareOn.exists_runModel (p : PtAt ex Csz) (hm : More p) (r : TwoRuns p.T p.P.Gp) (h : RunsOk (fw2 p) r) (ho : OwnPin r)
    (i : Fin D.R.m) : ∃ (C : Type) (_ : Finite C) (_ : MulAction p.P.Gp C) (M : TwoLevels D.host.E D.R.r p.P.Gp C)
      (ka : Wt M.Ψ D.R.r), RunModel p r h i M ka := by sorry
