-- Prove2me | solution 1 for GlobalTheory.T.lseq_of_level_isos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:47.446864+00:00
-- url     : https://prove2.me/submissions/ad1d8b86-50b6-429c-bdc5-36ffecb8a897

import Mathlib
import Definitions.hex_8a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfLevelIsos
import Definitions.hex_58.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfLevelIsosStatement
import Theorems.hex_ab.hex_59.Thm_GlobalTheory_CompanionTheory_TowerSeq_lseq_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [CommRing W] (l : ℕ) (S S' T T' : Sys.{1} W) (e : Sys.Hom S T (RingHom.id W)) (e' : Sys.Hom S' T' (RingHom.id W)), (∀ n, Function.Bijective (e.f n)) → (∀ n, Function.Bijective (e'.f n)) → LSeq l S S' → Nonempty (LSeq l T T') := by
  first | exact @GlobalTheory.CompanionTheory.TowerSeq.lseq_transport | exact GlobalTheory.CompanionTheory.TowerSeq.lseq_transport | (intros; apply GlobalTheory.CompanionTheory.TowerSeq.lseq_transport <;> assumption)
end _root_.GlobalTheory.T
