-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_verb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:42.340629+00:00
-- url     : https://prove2.me/submissions/65b5acbb-0957-402a-b8b1-36c169decde8

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  Formalism.L2.Pj CIndFrFix
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hTr : ChartIndepTruncSt) (hFix : FrTruncFixBSt) (hGerm : GermFixSt)
    (hInv : HarmInvSt) : ChartIndepSt2 := by
  intro E _ _ _ H Dw l Xo c _ hstar S _ _ _ y C C' k n F f f' hf hf' a P hP

  have hD : ∀ m ∈ P.support, m.degree ≤ P.support.sup (fun m => m.degree) :=
    fun m hm => Finset.le_sup (f := fun m => m.degree) hm

  have step : ∀ (C₀ : ChartAt Xo c y) (f₀ : Fin n → MvPowerSeries (Fin 1 × Fin C₀.d) S),
      (∀ b, IsGerm y C₀.d C₀.x C₀.B.A.act C₀.e C₀.wP k (F b) (f₀ b)) →
      ∃ (C₁ : ChartAt Xo c y) (f₁ : Fin n → MvPowerSeries (Fin 1 × Fin C₁.d) S),
        FrTruncC y C₁ ∧ (∀ b, IsGerm y C₁.d C₁.x C₁.B.A.act C₁.e C₁.wP k (F b) (f₁ b)) ∧
        chartVal C₁ k f₁ P = chartVal C₀ k f₀ P := by
    intro C₀ f₀ hf₀
    obtain ⟨e', hfr, hrig, cc, hT1, -, hsym, hbal, hu⟩ := hFix E H Dw l Xo c hstar S y C₀
    choose f₁ hf₁ hj using fun b =>
      hGerm E H Dw l Xo c hstar S y C₀ e' hfr hrig cc hT1 hu k (F b) (f₀ b) (hf₀ b)
    exact ⟨{ C₀ with e := e', frame := hfr, rig0 := hrig }, f₁, hT1, hf₁,
      hInv E H Dw l Xo c hstar S y C₀ (cc (P.support.sup fun m => m.degree)) (hsym _) (hbal _) k n
        (P.support.sup fun m => m.degree) f₀ f₁ (fun b => hj b _) a P hP hD⟩
  obtain ⟨C₁, f₁, hC₁, hf₁, e₁⟩ := step C f hf
  obtain ⟨C₂, f₂, hC₂, hf₂, e₂⟩ := step C' f' hf'
  rw [← e₁, ← e₂]
  exact hTr E H Dw l Xo c hstar S y C₁ C₂ hC₁ hC₂ k n F f₁ f₂ hf₁ hf₂ a P hP
end Formalism.MainNotions.ModuliIntegralCharts.H1
