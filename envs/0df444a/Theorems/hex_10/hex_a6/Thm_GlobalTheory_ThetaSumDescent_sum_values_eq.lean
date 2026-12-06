-- Prove2me | Theorems.hex_10.hex_a6.Thm_GlobalTheory_ThetaSumDescent_sum_values_eq
-- name    : GlobalTheory.ThetaSumDescent.sum_values_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:37:42.639998+00:00
-- url     : https://prove2.me/theorems/10a605cb-30ec-556a-bac9-131dba4a3852
-- title:
--   Theta Sum Descent: sum values eq
-- statement:
--   The Theta Sum Descent construction uses the sum values eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSecOfMoveInv.lean#L188-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSecOfMoveInv.lean#L188-L221

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.ThetaSumDescent.sum_values_eq [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (Λ : GenLat E n) (N : ℕ)
    (hU : Λ.Unimod) (hT : Λ.TrivAt l.M) (hO : Λ.LevOK N l.M) (a : (E →+* ℂ) × ℕ → ℕ) {T : Type} [Fintype T]
    (P : T → MvPolynomial (LtN Dw n) c.F)
    (hP : ∀ t, P t ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))
    (w w' : T → (Fin n → LevQ Dw l) → c.F) (β : c.F) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S)
    (x x' v v' : T → S) (hv : ∀ t, ShortValAt Xo c nab (w t) Λ β N (P t) y (v t))
    (hv' : ∀ t, ShortValAt Xo c nab (w' t) Λ β N (P t) y (v' t))
    (h : ∀ q mo, ∑ t, x' t * algebraMap c.F S (w' t q * (P t).coeff mo) =
      ∑ t, x t * algebraMap c.F S (w t q * (P t).coeff mo)) :
    ∑ t, x' t * v' t = ∑ t, x t * v t := by sorry
