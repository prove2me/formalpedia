-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ext_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:50:31.547184+00:00
-- url     : https://prove2.me/submissions/8a1e7cb1-4fa5-44db-83ab-0205033b07ee

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_51.hex_3b.Thm_PositivityTheory_KB_BlockInvariants_actL_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ∀ g, FInv ω g) {h : HS L N} (hh : h ∈ Pos L N) :
    ω h = ext (ω (one L N).1) h := by
  have h1 := hω (sec h)
  unfold FInv at h1
  have h2 := h1 h hh
  rw [actL_sec hh] at h2
  rw [← h2]
  ext v
  simp [ext]
end PositivityTheory.KB.BlockInvariants
