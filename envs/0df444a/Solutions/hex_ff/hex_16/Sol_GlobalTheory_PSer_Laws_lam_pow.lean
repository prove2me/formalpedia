-- Prove2me | solution 1 for GlobalTheory.PSer.Laws.lam_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:06.510397+00:00
-- url     : https://prove2.me/submissions/93ce1b0c-f497-41cf-be59-290ac1fc0e58

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Theorems.hex_b7.hex_79.Thm_GlobalTheory_PSer_Laws_pw_add
import Theorems.hex_4f.hex_e5.Thm_GlobalTheory_PSer_Laws_pw_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Laws
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PSer.Laws
theorem _root_.solution (h j k : ℕ) (x : Fl l) : lam h j (x ^ l ^ k) = lam h (j + k) x := by
  unfold lam
  refine tsum_congr fun n => ?_
  rw [← pw_nat, ← pw_add]
  congr 3
  push_cast; ring
end GlobalTheory.PSer.Laws
