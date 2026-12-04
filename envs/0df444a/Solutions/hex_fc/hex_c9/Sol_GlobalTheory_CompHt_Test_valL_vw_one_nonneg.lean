-- Prove2me | solution 1 for GlobalTheory.CompHt.Test.valL_vw_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:29.104996+00:00
-- url     : https://prove2.me/submissions/a77efe1e-a859-4fe5-8bcf-b38158b47c0b

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero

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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace GlobalTheory.CompHt.Test
theorem _root_.solution (G : WTZ E) (v : Rul Xo c → EReal) (h1 : depth_vw U G v ≠ ⊤) (h2 : depth_vw U G v ≠ ⊥)
    {w : cuspW Xo c U G} (hw : w ∈ latW U G) : 0 ≤ valL_vw U G 1 v w := by
  rw [valL_vw, Nat.cast_one, one_mul, EReal.sub_nonneg (Or.inr h1) (Or.inr h2)]
  exact iInf₂_le w hw
end GlobalTheory.CompHt.Test
