-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.mem_CmatSet_iff_Cy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:44:43.971395+00:00
-- url     : https://prove2.me/submissions/9eb21eb9-54c8-4d86-9f22-d3626cb614b7

import Definitions.hex_bb.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfH
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a8.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution (β : X.Ψ → Matrix (Fin r) (Fin r) ℂ) (hβ : ∀ τ, (β τ).BlockTriangular id)
    (y : UpI X.Ψ r → ℂ) :
    (fun τ => (β τ * Umat y τ : Matrix (Fin r) (Fin r) ℂ)) ∈ CmatSet X ↔ Lβ β y ∈ Cy X.Ψ r := by
  have hU : ∀ τ, (Umat y τ).BlockTriangular id := by
    intro τ a b h
    have h' : b < a := h
    simp only [Umat, Matrix.of_apply]
    rw [dif_neg (not_not.2 h')]
  have hP : ∀ τ, (β τ * Umat y τ).BlockTriangular id := fun τ => (hβ τ).mul (hU τ)
  simp only [Cy, CmatSet, Set.mem_setOf_eq]
  constructor
  · intro h i
    obtain ⟨⟨τ, a, b⟩, hi⟩ := i
    obtain ⟨_, h2, h3⟩ := h τ a b
    exact ⟨fun hab => h2 hab, fun hab => h3 (lt_of_le_of_ne (not_lt.1 hi) hab)⟩
  · intro h τ a b
    refine ⟨fun hab => hP τ hab, fun hab => ?_, fun hab => ?_⟩
    · subst hab
      exact (h ⟨(τ, a, a), lt_irrefl a⟩).1 rfl
    · exact (h ⟨(τ, a, b), not_lt.2 hab.le⟩).2 (ne_of_lt hab)
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
