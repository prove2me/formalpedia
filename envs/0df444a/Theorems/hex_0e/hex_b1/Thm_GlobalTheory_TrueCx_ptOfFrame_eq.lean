-- Prove2me | Theorems.hex_0e.hex_b1.Thm_GlobalTheory_TrueCx_ptOfFrame_eq
-- name    : GlobalTheory.TrueCx.ptOfFrame_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:29:32.428966+00:00
-- url     : https://prove2.me/theorems/0eb12593-f2f8-584d-af33-70999b938d1d
-- title:
--   True Cx: pt Of Frame eq
-- statement:
--   The True Cx construction uses the pt Of Frame eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FirstIndexEqOfUnfolded.lean#L308-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FirstIndexEqOfUnfolded.lean#L308-L313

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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {Comp : Type} [Fintype Comp] [Fintype Tau] (Y : Comp → Data E r) (hr : 0 < r)
  (hp : ∀ k, (Y k).p0 = r - j) (κ : ∀ k, Tau ≃ (Y k).Ψ)
  (B : ∀ k, BdData Tau j (r - j) (gammaU (Y k) hj (κ k))) (s : Comp → Tau → ℂˣ)

theorem GlobalTheory.TrueCx.ptOfFrame_eq (k : Comp) (x x' : (Y k).dom) {γ : GL (Fin r) E} (hγ : γ ∈ (Y k).Γ) {b : Frame (Y k).Ψ r}
    (hb : b ∈ Bor (Y k).Ψ r) (e : x'.1 = rmul (lact γ x.1) b) :
    ptOfFrame hj Y hr hp κ B s k x = ptOfFrame hj Y hr hp κ B s k x' := by sorry
