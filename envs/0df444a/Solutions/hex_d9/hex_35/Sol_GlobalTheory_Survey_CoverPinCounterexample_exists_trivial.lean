-- Prove2me | solution 1 for GlobalTheory.Survey.CoverPinCounterexample.exists_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:05.136254+00:00
-- url     : https://prove2.me/submissions/6c65a0ab-2479-4046-9e6d-359ef0b54ea6

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_LevelCover_exists_deltaDat_isLev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
theorem solution (hr : 1 ≤ Dw.p + Dw.q) (hA : l.A = 1) (Tup : Type) :
    ∃ d : DeltaDat Xo c n, d.pd = 1 ∧ d.I = ⊤ ∧ d.l₂ = l ∧ d.cδ = 1 ∧ CovPin Xo c (fun _ : Tup => d) := by
  obtain ⟨d, h1, h2, hl, -, -, h3, hlev, hs⟩ := GlobalTheory.LevelCover.exists_deltaDat_isLev E H Dw l Xo c hr n 1 ⊤ l Xo c rfl
    ⟨dvd_rfl, le_rfl, dvd_rfl⟩ (mul_one _).symm (Nat.coprime_one_left _) (Ideal.mul_top _).symm (top_sup_eq _)
  exact ⟨d, h1, h2, hl, h3, fun _ => ⟨hlev, by rw [hl]; exact hA, hs⟩⟩
