-- Prove2me | solution 1 for GlobalTheory.T.exists_ordQ_eq_ord_div_of_rational_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:44:09.794277+00:00
-- url     : https://prove2.me/submissions/6301a239-057b-4302-9262-2570e9401f12

import Mathlib
import Definitions.hex_c7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombination
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_4a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombinationStatement
import Theorems.hex_cf.hex_7e.Thm_GlobalTheory_FieldPair_exists_ordQ_eq_ord_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k K : Type} [Field k] [Field K] (c : k →+* K) (φ : K →₀ ℚ), φ 0 = 0 → ∃ (m : ℕ) (g : Kˣ), 0 < m ∧ ∀ E : Place c, E.ordQ φ = (E.ord (g : K) : ℚ) / m := by
  first | exact @GlobalTheory.FieldPair.exists_ordQ_eq_ord_div | exact GlobalTheory.FieldPair.exists_ordQ_eq_ord_div | (intros; apply GlobalTheory.FieldPair.exists_ordQ_eq_ord_div <;> assumption)
end _root_.GlobalTheory.T
