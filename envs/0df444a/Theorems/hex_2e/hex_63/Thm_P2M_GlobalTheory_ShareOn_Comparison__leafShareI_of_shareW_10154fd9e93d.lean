-- Prove2me | Theorems.hex_2e.hex_63.Thm_P2M_GlobalTheory_ShareOn_Comparison__leafShareI_of_shareW_10154fd9e93d
-- name    : P2M_GlobalTheory_ShareOn_Comparison__leafShareI_of_shareW_10154fd9e93d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:46:01.498964+00:00
-- url     : https://prove2.me/theorems/2e638ed2-effa-510a-bc80-43728c876ace
-- title:
--   P2 M Global Theory Share On Comparison  leaf Share I of share W 10154fd9e93d: P2 M Global Theory Share On Comparison  leaf Share I of share W 10154fd9e93d
-- statement:
--   The P2 M Global Theory Share On Comparison  leaf Share I of share W 10154fd9e93d construction uses the P2 M Global Theory Share On Comparison  leaf Share I of share W 10154fd9e93d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeafShareIOfShareW.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeafShareIOfShareW.lean#L103-L120

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_25.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeafShareIOfShareW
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Comparison₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem P2M_GlobalTheory_ShareOn_Comparison__leafShareI_of_shareW_10154fd9e93d (p : PtAt ex Csz) {Pm : ParameterChoice' D L} {Tp : ParamsT D L Pm} {r : TwoRuns p.T p.P.Gp}
    {c : OnConst} {O : Obj p c} (hR : RecAt p Tp r O) (hW : ∀ i, ShareW p i (1 / (4 * ((D.R.f : ℝ) * D.R.k) ^ 3))) :
    LeafShareI O := by sorry

alias «GlobalTheory».«ShareOn».«Comparison₂».«leafShareI_of_shareW» := P2M_GlobalTheory_ShareOn_Comparison__leafShareI_of_shareW_10154fd9e93d
