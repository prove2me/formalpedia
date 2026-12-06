-- Prove2me | solution 1 for GlobalTheory.T.flat_thickening_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:18.993464+00:00
-- url     : https://prove2.me/submissions/e69dec10-8e1f-4724-9626-65b1edb3021b

import Mathlib
import Definitions.hex_35.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotient
import Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotientStatement
import Theorems.hex_6b.hex_20.Thm_GlobalTheory_CompanionTheory_FlatThick_flatT_qT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] [PerfectRing k l] (O : Type) [CommRing O] (F : B.Fn O) (ρ : O →+* k) (n : ℕ) (hn : n ≠ 0) (T : Thick (Wc.L l F ρ (n + 1))), FlatT T → FlatT (qT hn T) := by
  first | exact @GlobalTheory.CompanionTheory.FlatThick.flatT_qT | exact GlobalTheory.CompanionTheory.FlatThick.flatT_qT | (intros; apply GlobalTheory.CompanionTheory.FlatThick.flatT_qT <;> assumption)
end _root_.GlobalTheory.T
