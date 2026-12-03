-- Prove2me | solution 1 for CrystallineSemistableComparison.B.cl_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:03.670582+00:00
-- url     : https://prove2.me/submissions/b56c56cc-01b7-44a0-af95-8c66b832878a

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
namespace CrystallineSemistableComparison.B
theorem _root_.solution {ι : Type*} [Finite ι] (P : ι → ℕ → Prop) (hP : ∀ i a b, a ≤ b → P i a → P i b)
    (h : ∀ i, ∃ n, P i n) : ∃ N, ∀ i, P i N := by
  cases nonempty_fintype ι
  choose n hn using h
  exact ⟨∑ i, n i, fun i => hP i _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hn i)⟩
end CrystallineSemistableComparison.B
