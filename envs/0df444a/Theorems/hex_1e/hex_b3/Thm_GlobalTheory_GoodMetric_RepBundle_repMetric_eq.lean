-- Prove2me | Theorems.hex_1e.hex_b3.Thm_GlobalTheory_GoodMetric_RepBundle_repMetric_eq
-- name    : GlobalTheory.GoodMetric.RepBundle.repMetric_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:10:45.068236+00:00
-- url     : https://prove2.me/theorems/1eb3807e-97fc-546e-9fcc-3557067c098c
-- title:
--   Rep Bundle: rep Metric eq
-- statement:
--   The Rep Bundle construction uses the rep Metric eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L269-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L269-L272

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix ComplexOrder Topology ContDiff
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RepBundle
open Filter
variable {ι : Type} {m : ι → ℕ} {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ} (ρ : PolyRep m)
variable {E : Fr (ratOf X) m 0}
variable (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ)
variable {H} {O : X.X.Opens}

theorem GlobalTheory.GoodMetric.RepBundle.repMetric_eq (hH : IsMetricOn E O H) {y : CxPts X.str σ} (hy : y ∈ ptsIn X.str σ O)
    {B : Mat (fun _ : Unit => ρ.M) X.Fn} (hB : B ∈ (repFr ρ E).S (under y)) {A : Mat m X.Fn}
    (hA : A ∈ E.S (under y)) : repMetric ρ H E B y () = gramIn ρ H B A y := by sorry
