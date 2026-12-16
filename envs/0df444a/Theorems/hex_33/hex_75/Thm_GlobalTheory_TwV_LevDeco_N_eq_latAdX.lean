-- Prove2me | Theorems.hex_33.hex_75.Thm_GlobalTheory_TwV_LevDeco_N_eq_latAdX
-- name    : GlobalTheory.TwV.LevDeco.N_eq_latAdX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:29.273711+00:00
-- url     : https://prove2.me/theorems/337511d9-5af8-5089-880d-e3843cbaf725
-- title:
--   Lev Deco: N eq lat Ad X
-- statement:
--   The Lev Deco construction uses the N eq lat Ad X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointMulLevelSameDecoration.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointMulLevelSameDecoration.lean#L45-L48

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_85.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatAtRep
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledLatticeVectorMemDualBaseLatticeCompletionStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointMulLevelSameDecoration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.LevDeco
open scoped TensorProduct
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}

theorem GlobalTheory.TwV.LevDeco.N_eq_latAdX {A : AdData t u μ St} {a : 𝓞 D.host.E} {j : ℕ} {hj : j ≤ D.R.m} {β : (St j hj).Ch} {y : UA D j hj}
    {q : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) j} (hq : IsPtAd A a j hj β y q) : q.deco.1.N = latAdX A a j hj β y.1 := by sorry
