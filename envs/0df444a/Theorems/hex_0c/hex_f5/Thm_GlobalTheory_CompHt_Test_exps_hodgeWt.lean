-- Prove2me | Theorems.hex_0c.hex_f5.Thm_GlobalTheory_CompHt_Test_exps_hodgeWt
-- name    : GlobalTheory.CompHt.Test.exps_hodgeWt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:12.532042+00:00
-- url     : https://prove2.me/theorems/0cf51dfe-6d55-59eb-96d9-f5abfd3d547f
-- title:
--   Test: exps hodge Wt
-- statement:
--   The Test construction uses the exps hodge Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L102-L105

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

theorem GlobalTheory.CompHt.Test.exps_hodgeWt (τ : Psi H) (i j : ℕ) (hi : i < Dw.p) (hj : j < Dw.q) :
    (wtOf Dw (hodgeWt Dw) 0).1 (τ.1, i) = 0 ∧ (wtOf Dw (hodgeWt Dw) 0).1 (conjEmb τ.1, j) = 1 := by sorry
