-- Prove2me | solution 2 for GlobalTheory.Survey.CoverPinCounterexample.exists_covPin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:18:43.189477+00:00
-- url     : https://prove2.me/submissions/cf924bf3-82f8-4373-bc14-2e028cf0ce28

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Theorems.hex_d9.hex_35.Thm_GlobalTheory_Survey_CoverPinCounterexample_exists_trivial
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
namespace GlobalTheory.Survey.CoverPinCounterexample
theorem _root_.solution (hr : 1 ≤ Dw.p + Dw.q) (Tup : Type) [Nonempty Tup] :
    (∃ dδ : Tup → DeltaDat Xo c n, CovPin Xo c dδ) ↔ l.A = 1 := by
  constructor
  · rintro ⟨dδ, h⟩
    obtain ⟨t⟩ := ‹Nonempty Tup›
    have h1 := (h t).1.1.2.2
    rw [(h t).2.1] at h1
    exact Nat.dvd_one.1 h1
  · intro hA
    obtain ⟨d, -, -, -, -, h⟩ := exists_trivial (n := n) Xo c hr hA Tup
    exact ⟨_, h⟩
end GlobalTheory.Survey.CoverPinCounterexample
