-- Prove2me | solution 1 for GlobalTheory.ThetaSumDescent.exists_sec_theta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:45.193099+00:00
-- url     : https://prove2.me/submissions/83c7fb58-3e87-4c32-99f9-1c59a35dae32

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_6a.hex_60.Thm_GlobalTheory_shortThetaValue_existsUnique_natural
import Theorems.hex_c6.hex_7f.Thm_GlobalTheory_thetaValue_weight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.CoverDescent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaSumDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (Λ : GenLat E n) (N : ℕ)
    (hU : Λ.Unimod) (hT : Λ.TrivAt l.M) (hO : Λ.LevOK N l.M) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F)
    (hP : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))
    (w : (Fin n → LevQ Dw l) → c.F) (β : c.F) :
    ∃ th ∈ sec Xo c a n, ∀ (k : Type) [Field k] [Algebra c.F k] (y : FrPt Xo c k),
      ShortValAt Xo c nab w Λ β N P y (evR Xo c th y) := by
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have hC := GlobalTheory.chartIndependence_unconditional
  have hAll := GlobalTheory.Frames.allTest_of_secBaseChange hL.secBaseChange E H Dw l Xo c
  obtain ⟨hex, hnat⟩ := GlobalTheory.shortThetaValue_existsUnique_natural hL hC E H Dw l Xo c nab hnab n Λ N hU hT hO a P hP w β
  refine ⟨fun p y => (hex p.R y).exists.choose, ⟨fun p q φ y z h => ?_, fun p t y y' h => ?_⟩, fun k _ _ y => ?_⟩
  · exact (hnat _ _ φ y z h _ _ (hex p.R y).exists.choose_spec (hex q.R z).exists.choose_spec).symm
  · exact (hex p.R y').unique (hex p.R y').exists.choose_spec
      ((GlobalTheory.thetaValue_weight hL hC E H Dw l Xo c nab hnab p.R y y' t h n a P).2 hP _ Λ _ N _
        (hex p.R y).exists.choose_spec)
  · have hy := hAll k y
    obtain ⟨v, hv, -⟩ := hex k y
    unfold evR evalAt
    rw [dif_pos hy, hnat _ _ _ _ y hy.choose_spec.choose_spec.choose_spec _ v (hex _ _).exists.choose_spec hv]
    exact hv
