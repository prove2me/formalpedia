-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.MajorantNormalForms.exists_normal_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:29:40.196002+00:00
-- url     : https://prove2.me/submissions/38c792f3-c406-4440-a460-b9d10eb69c7f

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_d6.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentCoefficientShift
import Definitions.hex_88.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantNormalForms
import Theorems.hex_07.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_exists_normal
import Theorems.hex_c0.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_gram_normal
import Theorems.hex_84.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_maj_normal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.MajorantNormalForms
open Matrix NumberField Complex
open scoped ComplexConjugate ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.MajorantNormalForms
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ b ∈ Bor X.Ψ r, ∀ τ : X.Ψ,
      gram τ.1 X.Gm (mat (rmul x b) τ) = diagonal (fun a : Fin r => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) ∧
      ∀ v, X.maj x τ v = ∑ a, ‖((mat (rmul x b) τ)⁻¹ *ᵥ v) a‖ ^ 2 := by
  choose B hBd hBt hB using fun τ => exists_normal X hx τ
  refine ⟨fun τ => B τ, fun τ => ⟨hBd τ, hBt τ⟩, fun τ => ⟨?_, fun v => ?_⟩⟩
  · exact gram_normal X hx τ (hBd τ) (hBt τ) (hB τ)
  · exact maj_normal X hx τ (hBd τ) (hB τ) v
end ReciprocityTheory.ChartRestriction.G.FD.MajorantNormalForms
