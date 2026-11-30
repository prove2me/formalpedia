-- Prove2me | solution 1 for GlobalTheory.DegCnt.BlockMinor.exists_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:29.994342+00:00
-- url     : https://prove2.me/submissions/897ecfa3-4882-46ab-a002-9b2b2bc4e5ed

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_20.hex_33.Thm_GlobalTheory_DegCnt_BlockMinor_entry_symm
import Theorems.hex_f1.hex_29.Thm_GlobalTheory_DegCnt_BlockMinor_exists_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.BlockMinor
variable {K : Type} [Field K]
namespace GlobalTheory.DegCnt.BlockMinor
theorem _root_.solution (bs : List (Kˣ × ℕ+)) (a : ℕ) (ha : a < (bs.map fun b => (b.2 : ℕ)).sum) :
    ∃ b < (bs.map fun b => (b.2 : ℕ)).sum, ptEntryL bs a b ≠ 0 ∧ ∀ a', ptEntryL bs a' b ≠ 0 → a' = a := by
  obtain ⟨l, s, t, ε, h1, h2, h3, h4, -⟩ := exists_block bs a ha
  have hb : l + (l + s) - a - 1 < (bs.map fun b => (b.2 : ℕ)).sum := by omega
  have h5 : ptEntryL bs a (l + (l + s) - a - 1) ≠ 0 := by
    rw [h4, if_pos (by omega)]; exact t.ne_zero
  refine ⟨_, hb, h5, fun a' h6 => ?_⟩
  obtain ⟨l', s', t', ε', -, -, -, h7, -⟩ := exists_block bs _ hb
  rw [entry_symm, h7] at h5 h6
  have h8 := of_not_not (mt (fun h => if_neg h) h5)
  have h9 := of_not_not (mt (fun h => if_neg h) h6)
  omega
end GlobalTheory.DegCnt.BlockMinor
