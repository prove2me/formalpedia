-- Prove2me | Theorems.hex_3e.hex_20.Thm_GlobalTheory_ShareOn_half_le_plGw
-- name    : GlobalTheory.ShareOn.half_le_plGw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:37:52.538752+00:00
-- url     : https://prove2.me/theorems/3e20454d-afd6-552d-9b55-f097a4de21cc
-- title:
--   Share On: half le pl Gw
-- statement:
--   The Share On construction uses the half le pl Gw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitsCompletelyTypePrime.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitsCompletelyTypePrime.lean#L39-L46

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_3a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUnipotentModIdealModConjIdealStatement
import Definitions.hex_03.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentModIdealOfTrivialModHalfStatement
import Definitions.hex_2d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeUnitriangularUnipotentModPlaceStatement
import Definitions.hex_7e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOverTypePrimeFixedPlaceOrConjStatement
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsCompletelyTypePrime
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open GlobalTheory GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.ShareOn.half_le_plGw (p : PtAt ex Csz) (r : TwoRuns p.T p.P.Gp) (h : RunsOk (fw2 p) r) (k : Fin 2) (v : D.nd.PlG k) :
    p.T.Q.l.Mb ≤ (D.naut.plGw k v).asIdeal := by sorry
