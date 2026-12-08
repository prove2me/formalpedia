-- Prove2me | Theorems.hex_2d.hex_a0.Thm_P2M_GlobalTheory_TrueCx_frameCo_isUnit___d3d78acf4a31
-- name    : P2M_GlobalTheory_TrueCx_frameCo_isUnit___d3d78acf4a31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:29:16.723545+00:00
-- url     : https://prove2.me/theorems/2da0dbb8-0e48-552a-b68d-7a502896197c
-- title:
--   P2 M Global Theory True Cx frame Co is Unit   d3d78acf4a31: P2 M Global Theory True Cx frame Co is Unit   d3d78acf4a31
-- statement:
--   The P2 M Global Theory True Cx frame Co is Unit   d3d78acf4a31 construction uses the P2 M Global Theory True Cx frame Co is Unit   d3d78acf4a31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FirstIndexEqOfUnfolded.lean#L236-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FirstIndexEqOfUnfolded.lean#L236-L244

import Mathlib
import Definitions.hex_c8.hex_c0.Def_Formalism_LocalToGlobal_LatticeGeometry_NormDetInf
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_ExistsFundSetOrth
import Definitions.hex_f7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuAllData
import Definitions.hex_0b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfFamily
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_a4.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InvariantDataMet
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.TrueCx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) {j : ℕ} (hj : j ≤ r) {Tau : Type} (ι : Tau → X.Ψ)

theorem P2M_GlobalTheory_TrueCx_frameCo_isUnit___d3d78acf4a31 (hp : X.p0 = r - j) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) :
    IsUnit (frameCo X hj x τ).toBlocks₂₂.det := by sorry

alias «GlobalTheory».«TrueCx».«frameCo_isUnit₂₂» := P2M_GlobalTheory_TrueCx_frameCo_isUnit___d3d78acf4a31
