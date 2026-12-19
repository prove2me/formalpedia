-- Prove2me | Theorems.hex_38.hex_68.Thm_GlobalTheory_Mem_LiteralAutomorphy_GridRow_rowE_full_grid
-- name    : GlobalTheory.Mem.LiteralAutomorphy.GridRow.rowE_full_grid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:56:31.591248+00:00
-- url     : https://prove2.me/theorems/38687744-027b-5e29-8790-938b6fbf2314
-- title:
--   Grid Row: row E full grid
-- statement:
--   The Grid Row construction uses the row E full grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvPSizeRowsDlog.lean#L30-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvPSizeRowsDlog.lean#L30-L64

import Mathlib
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTestSetting
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeastSplitAuxiliaryPrimeLtScaleBound
import Definitions.hex_a0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightOnePlacesAreTwistPlacesOfWitness
import Definitions.hex_7d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BwitFrameTwists
import Definitions.hex_3e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowEListPinPt
import Definitions.hex_77.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvPSizeRowsDlog
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3a.hex_58.Thm_GlobalTheory_PtCore_PtFam_pt
import Theorems.hex_54.hex_b7.Thm_PI_SqfDivDeg_W_pt
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy GlobalTheory.Mem.LiteralAutomorphy.GridRow
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.LiteralAutomorphy.GridRow.rowE_full_grid (hL : GlobalTheory.Published.LocalLanglandsGL) (CF : ℝ) (N : NExt hL) (S : SExt) (Γ : GeoP) : RowE (IsGoodE (prmR (NEa hL N (GridA CF)) S Γ).s) (IsLinked (prmR (NEa hL N (GridA CF)) S Γ)) fun _ D O c b => ∀ t : b.Comparison₂, (b.part t).pt.Ties → ∀ G₀ : GlobalTheory.BigTop.Fun.Grid (b.part t).pt CF, ∃ G : GlobalTheory.BigTop.Fun.Grid (b.part t).pt CF, G.pl.v0 = G₀.pl.v0 ∧ G.pl.w G.pl.v0 = G₀.pl.w G₀.pl.v0 ∧ (∀ a : Fin D.R.m, G.ch.chiH (a.1 + 1) = G₀.ch.chiH (a.1 + 1)) ∧ Full (b.part t).pt.R.toRealDat G := by sorry
