-- Prove2me | solution 1 for GlobalTheory.Survey.CoverPinCounterexample.pd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:41:58.226978+00:00
-- url     : https://prove2.me/submissions/930ed57d-de4c-4d95-b024-1168bd4d7e5a

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Theorems.hex_75.hex_f2.Thm_GlobalTheory_LevelCoverDatum_half_mul_conj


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
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}
namespace GlobalTheory.Survey.CoverPinCounterexample
theorem _root_.solution (d : DeltaDat Xo c n) (h : d.IsLev) {P : Ideal (𝓞 E)} (hI : d.I ≤ P) : (d.pd : 𝓞 E) ∈ P := by
  have h1 := GlobalTheory.LevelCoverDatum.half_mul_conj d h
  have : Ideal.span {(d.pd : 𝓞 E)} ≤ d.I := h1 ▸ Ideal.mul_le_left
  exact hI (this (Ideal.subset_span rfl))
end GlobalTheory.Survey.CoverPinCounterexample
