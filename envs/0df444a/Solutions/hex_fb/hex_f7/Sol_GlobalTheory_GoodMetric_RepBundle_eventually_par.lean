-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RepBundle.eventually_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:41:49.267503+00:00
-- url     : https://prove2.me/submissions/9c4950c9-d56d-417c-aa38-3b379feba38a

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
import Theorems.hex_f4.hex_ac.Thm_GlobalTheory_GoodMetric_RepBundle_eventually_regAt
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_FlagBundle_mem_O_ratOf
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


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
theorem _root_.solution [Fintype ι] {g : Mat m X.Fn} (hg : Par 0 ((ratOf X).O (under y)).toSubring g) :
    ∀ᶠ z in 𝓝 y, Par 0 ((ratOf X).O (under z)).toSubring g := by
  have h1 : ∀ᶠ z in 𝓝 y, ∀ τ i j, RegAt (under z) (g τ i j) :=
    eventually_all.2 fun τ => eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_regAt (mem_O_ratOf.1 ((hg τ).1 i j))
  have h2 : ∀ᶠ z in 𝓝 y, ∀ τ, RegAt (under z) (g τ).det⁻¹ :=
    eventually_all.2 fun τ => eventually_regAt (mem_O_ratOf.1 (hg τ).2.2.1)
  filter_upwards [h1, h2] with z hz hz'
  exact fun τ => ⟨fun i j => mem_O_ratOf.2 (hz τ i j), (hg τ).2.1, mem_O_ratOf.2 (hz' τ),
    fun i j hi => absurd hi (Nat.not_lt_zero _)⟩
end GlobalTheory.GoodMetric.RepBundle
