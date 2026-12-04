-- Prove2me | solution 1 for GlobalTheory.ProjLoc.exists_holo_pullRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:11.937263+00:00
-- url     : https://prove2.me/submissions/54c1b5c7-0d54-42f8-a512-7117368ed453

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeAppLEChartIff
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_b3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatio
import Theorems.hex_91.hex_67.Thm_GlobalTheory_ProjLoc_exists_entire_of_chart
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points GlobalTheory.CxPts
open scoped LinearAlgebra.Projectivization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjLoc
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {N : ℕ}
namespace GlobalTheory.ProjLoc
theorem _root_.solution (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (σ : k →+* ℂ)
    (N : ℕ) (i : X ⟶ PSpace k N) [IsClosedImmersion i] (hp : i ≫ PSpace.str k N = p)
    (a : Fin (N + 1)) (V : X.Opens) (f : Γ(X, V)) (x : CxPts p σ) (hxV : x ∈ ptsIn p σ V)
    (hxW : x ∈ ptsIn p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a)) :
    ∃ Ψ : (Fin (N + 1) → ℂ) → ℂ, DifferentiableAt ℂ Ψ
      (fun j => ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a) (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) x) ∧
      ∀ᶠ y in 𝓝 x, ev p σ V f y =
        Ψ (fun j => ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a) (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) y) := by
  have hU : IsAffineOpen (i ⁻¹ᵁ ProjSpace.chart k N a) := (ProjSpace.isAffineOpen_chart k N a).preimage i
  obtain ⟨h, hhV, hh⟩ := hU.exists_basicOpen_le (V := V) ⟨_, mem_ptsIn.1 hxV⟩ (mem_ptsIn.1 hxW)
  have hB : x ∈ ptsIn p σ (X.basicOpen h) := mem_ptsIn.2 hh
  have := hU.isLocalization_basicOpen h
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj h (resG X hhV f)
  have hg' : resG X hhV f * resG X (X.basicOpen_le h) h ^ n = resG X (X.basicOpen_le h) g := hg
  obtain ⟨Φg, hΦg, eg⟩ := exists_entire_of_chart (σ := σ) i hp a g
  obtain ⟨Φh, hΦh, eh⟩ := exists_entire_of_chart (σ := σ) i hp a h
  have hne : Φh (fun j => ev p σ _ (ProjSpace.pullRatio i _ a le_rfl j) x) ≠ 0 :=
    eh x hxW ▸ (mem_ptsIn_basicOpen hxW h).1 hB
  refine ⟨fun w => Φg w * (Φh w ^ n)⁻¹,
    (hΦg _).mul (((hΦh _).pow n).inv (pow_ne_zero n hne)), ?_⟩
  filter_upwards [(isOpen_ptsIn _).mem_nhds hB] with y hy
  have hyW : y ∈ ptsIn p σ (i ⁻¹ᵁ ProjSpace.chart k N a) := ptsIn_mono (X.basicOpen_le h) hy
  have e := congrArg (evHom hy) hg'
  rw [map_mul, map_pow, ← ev_eq, ← ev_eq, ← ev_eq, ev_res _ hy, ev_res _ hy, ev_res _ hy] at e
  rw [← eg y hyW, ← eh y hyW]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n ((mem_ptsIn_basicOpen hyW h).1 hy))).2 e
end GlobalTheory.ProjLoc
