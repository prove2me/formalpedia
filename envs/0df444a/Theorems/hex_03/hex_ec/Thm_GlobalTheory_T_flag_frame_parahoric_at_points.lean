-- Prove2me | Theorems.hex_03.hex_ec.Thm_GlobalTheory_T_flag_frame_parahoric_at_points
-- name    : GlobalTheory.T.flag_frame_parahoric_at_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:28.786656+00:00
-- url     : https://prove2.me/theorems/03ecf40c-5590-5f67-9eaa-0ce3761807fc
-- title:
--   T: flag frame parahoric at points
-- statement:
--   The T construction uses the flag frame parahoric at points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameParahoricAtPointsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameParahoricAtPointsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPoints
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPointsStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_frame_parahoric_at_points : ∀ (ι : Type) [Fintype ι] (N : ℕ) (Y : GlobalTheory.ProjVar.Var ℚ) (j : Y.X ⟶ GlobalTheory.FlagZ.Fl ι N) (φ : (GlobalTheory.ProjVar.proj ℚ 0).Fn →ₐ[ℚ] Y.Fn), (GlobalTheory.FlagBundle.ratOf (GlobalTheory.ProjVar.proj ℚ 0)).IsHom (GlobalTheory.FlagBundle.ratOf Y) φ (GlobalTheory.FlagQ.toPt Y) → ∀ (z : Y.X) (A' : GlobalTheory.FlagBundle.Mat (fun _ : ι => N) Y.Fn), GlobalTheory.FlagQ.IsFrame j z A' → ∀ A ∈ (GlobalTheory.FlagQ.triv ι N).S (GlobalTheory.FlagQ.toPt Y z), GlobalTheory.FlagBundle.Par 0 ((GlobalTheory.FlagBundle.ratOf Y).O z).toSubring (A' * (A.map φ)⁻¹) := by sorry
