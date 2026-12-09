-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RepBundle.eventually_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:26.612846+00:00
-- url     : https://prove2.me/submissions/cae9dbc6-765c-4c67-abdd-56d9e4949a46

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn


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
variable {ι : Type} {m : ι → ℕ} {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ}
variable {y : CxPts X.str σ} {u v : CxPts X.str σ → ℂ}
namespace GlobalTheory.GoodMetric.RepBundle
theorem _root_.solution {f : X.Fn} (hf : RegAt (under y) f) : ∀ᶠ z in 𝓝 y, RegAt (under z) f := by
  obtain ⟨U, hU, a, rfl⟩ := hf.exists_fnOf
  filter_upwards [(isOpen_ptsIn U).mem_nhds (mem_ptsIn.2 hU)] with z hz
  exact regAt_fnOf (mem_ptsIn.1 hz) _ a
end GlobalTheory.GoodMetric.RepBundle
