-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.hfun_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:20.323766+00:00
-- url     : https://prove2.me/submissions/0e295ef8-79b9-4c1d-8a30-2b131820137a

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
import Theorems.hex_2b.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_tube_dom
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
namespace ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
theorem _root_.solution (P : Frame X.Ψ r → ℂ) (la : Wt X.Ψ r) (hP : X.IsSec la P) (hx : x ∈ X.dom)
    (hξ : X.IsIso ξ) (hω : Submodule.span ℤ (Set.range ω) = RealEmbeddingCharacters.perL X la) :
    ∀ s ∈ ReciprocityTheory.L2DbarEstimates.Y.tube n (Om X ξ x ω), ∀ m : Fin n → ℤ,
      hfun X P ξ x ω (s + fun k => (m k : ℂ)) = hfun X P ξ x ω s := by
  intro s hs m
  have hS := tube_dom X ω hx hξ hs
  have hp : (fun τ => ∑ j, (m j : ℝ) * ω j τ) ∈ X.periods la := by
    have h1 : (fun τ => ∑ j, (m j : ℝ) * ω j τ) ∈ RealEmbeddingCharacters.perL X la := by
      rw [← hω]
      have e : (fun τ => ∑ j, (m j : ℝ) * ω j τ) = ∑ j, (m j) • ω j := by
        funext τ
        simp [Finset.sum_apply, zsmul_eq_mul]
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    first
      | exact h1
      | exact (AddSubgroup.mem_toIntSubmodule _).mp h1
  have hsum : (fun τ => ∑ j, (s + fun k => (m k : ℂ)) j * (ω j τ : ℂ)) =
      TransvectionPeriodicity.cR X (fun τ => ∑ j, (m j : ℝ) * ω j τ) + fun τ => ∑ j, s j * (ω j τ : ℂ) := by
    funext τ
    simp only [Pi.add_apply, TransvectionPeriodicity.cR]
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  show P (X.flow ξ (fun τ => ∑ j, (s + fun k => (m k : ℂ)) j * (ω j τ : ℂ)) x) =
    P (X.flow ξ (fun τ => ∑ j, s j * (ω j τ : ℂ)) x)
  first
    | rw [hsum, ← EmbeddingHermitianPairs.flow_flow (X := X) hξ.2.1]
    | rw [hsum, ← AdmissibleHermitianColumns.flow_flow (X := X) hξ.2.1]
  exact TransvectionPeriodicity.sec_periodic X la P hP hξ.1 hξ.2.1 hp _ hS
end ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
