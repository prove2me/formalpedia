-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.CountRank.card_sub_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:08:08.294515+00:00
-- url     : https://prove2.me/submissions/ebb9026b-cf2e-4338-9379-e07fdebcf154

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetry
import Theorems.hex_b0.hex_43.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CountRank
open Module
variable {k : Type} [Field k] [Fintype k]
namespace GlobalTheory.CompanionTheory.Jp.CountRank
theorem _root_.solution {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {n : ℕ} (hV : finrank k V = n) (d : ℕ) (hd : d ≤ n) :
    Nat.card {K : Submodule k V // finrank k K = d} =
      Nat.card {K : Submodule k V // finrank k K = n - d} := by
  apply le_antisymm (card_sub_le hV d hd)
  have := card_sub_le hV (n - d) (Nat.sub_le n d)
  rwa [Nat.sub_sub_self hd] at this
end GlobalTheory.CompanionTheory.Jp.CountRank
