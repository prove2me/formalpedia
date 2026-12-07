-- Prove2me | solution 1 for GlobalTheory.T.witt_level_one_graded_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:32:48.750596+00:00
-- url     : https://prove2.me/submissions/39dbdd99-9bf2-42c2-9240-2644a8b2605f

import Mathlib
import Definitions.hex_37.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneGradedFinite
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneGradedFiniteStatement
import Theorems.hex_9b.hex_f2.Thm_GlobalTheory_CompanionTheory_FibGr_level_one_gr_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q] (ρ : O →+* k) (U : Cov q) (r j : ℕ),
    Module.Finite (Wc.Wm l k 1) (CH.H (sq (sFil (St (γ := Wc.pd l k 1) (p := l) (q := q) (κ := (Wc.res l k 1).comp ρ) ⊤ (Set.range U.U)) r) (sFil (St (γ := Wc.pd l k 1) (p := l) (q := q) (κ := (Wc.res l k 1).comp ρ) ⊤ (Set.range U.U)) ((r : ℤ) + 1))) j) := by
  first | exact @GlobalTheory.CompanionTheory.FibGr.level_one_gr_finite | exact GlobalTheory.CompanionTheory.FibGr.level_one_gr_finite | (intros; apply GlobalTheory.CompanionTheory.FibGr.level_one_gr_finite <;> assumption)
