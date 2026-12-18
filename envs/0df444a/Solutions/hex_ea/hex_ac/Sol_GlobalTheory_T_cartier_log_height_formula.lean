-- Prove2me | solution 1 for GlobalTheory.T.cartier_log_height_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:49:31.77712+00:00
-- url     : https://prove2.me/submissions/5fb1bd78-843c-4870-a1a6-6534a3836b62

import Mathlib
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierLogHeightFormula
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_a6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierLogHeightFormulaStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_CovolFin_lg_detOmSym
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.what₂.LL)) (e : GlobalTheory.TrueGeo.Ext v) (y : AlgPt (O.var c)), (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).lg v e y = Real.log (e.w (valAt y.1 (genAt (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).D (below y.1) / ∏ k : Fin (D.R.f * O.N), genAt (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).D (below y.1) ^ (-1 : ℤ)))) - ∑ k : Fin (D.R.f * O.N), (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).lg v e y := by
  first | exact @GlobalTheory.CovolFin.lg_detOmSym | exact GlobalTheory.CovolFin.lg_detOmSym | (intros; apply GlobalTheory.CovolFin.lg_detOmSym <;> assumption)
end _root_.GlobalTheory.T
