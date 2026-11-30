-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.exists_ext_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:25.991214+00:00
-- url     : https://prove2.me/submissions/33918870-8eea-45d3-a02e-2bfa6e25ea5e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
theorem _root_.solution {X : Type} [TopologicalSpace X] [CompactSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : X → F}
    (hg : Continuous g) (hinj : Function.Injective g) {u : X → ℝ}
    (hloc : ∀ x₀, ∃ f : F → ℝ, (∀ᶠ w in 𝓝 (g x₀), ContDiffAt ℝ 𝕟 f w) ∧
      ∀ᶠ y in 𝓝 x₀, f (g y) = u y) :
    ∃ v : F → ℝ, ContDiff ℝ 𝕟 v ∧ ∀ x, v (g x) = u x := by
  classical
  let t : F → Set ℝ := fun w => {v | ∀ x, g x = w → v = u x}
  have ht : ∀ w, Convex ℝ (t w) := by
    intro w a ha b hb s r hs hr hsr x hx
    show s • a + r • b = u x
    rw [ha x hx, hb x hx, ← add_smul, hsr, one_smul]
  have Hloc : ∀ w, ∃ U ∈ 𝓝 w, ∃ f : F → ℝ, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 𝕟 f U ∧
      ∀ y ∈ U, f y ∈ t y := by
    intro w
    by_cases hw : w ∈ Set.range g
    · obtain ⟨x₀, rfl⟩ := hw
      obtain ⟨f, hf, hfu⟩ := hloc x₀
      have hN : x₀ ∈ interior {y | f (g y) = u y} := mem_interior_iff_mem_nhds.2 hfu
      have hC : IsClosed (g '' (interior {y | f (g y) = u y})ᶜ) :=
        (isOpen_interior.isClosed_compl.isCompact.image hg).isClosed
      have hx : g x₀ ∉ g '' (interior {y | f (g y) = u y})ᶜ := by
        rintro ⟨y, hy, e⟩
        exact hy (hinj e ▸ hN)
      refine ⟨{w | ContDiffAt ℝ 𝕟 f w} ∩ (g '' (interior {y | f (g y) = u y})ᶜ)ᶜ,
        Filter.inter_mem hf (hC.isOpen_compl.mem_nhds hx), f, ?_, ?_⟩
      · exact contMDiffOn_iff_contDiffOn.2 fun w hw => (show ContDiffAt ℝ 𝕟 f w from hw.1).contDiffWithinAt
      · rintro w ⟨_, hw⟩ x rfl
        have hxN : x ∈ interior {y | f (g y) = u y} := by
          by_contra h
          exact hw ⟨x, h, rfl⟩
        exact (interior_subset hxN : x ∈ {y | f (g y) = u y})
    · refine ⟨(Set.range g)ᶜ, (isCompact_range hg).isClosed.isOpen_compl.mem_nhds hw, fun _ => 0,
        contMDiffOn_const, ?_⟩
      rintro w hw x rfl
      exact absurd ⟨x, rfl⟩ hw
  obtain ⟨v, hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, F) (n := (⊤ : ℕ∞)) ht Hloc
  exact ⟨v, contMDiff_iff_contDiff.1 v.contMDiff, fun x => hv (g x) x rfl⟩
end GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
