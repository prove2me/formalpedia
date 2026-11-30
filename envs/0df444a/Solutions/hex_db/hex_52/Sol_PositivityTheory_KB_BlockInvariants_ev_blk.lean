-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ev_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:17.387034+00:00
-- url     : https://prove2.me/submissions/d8e6d178-96e0-4b32-b80c-352d3c624fdc

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Theorems.hex_0a.hex_16.Thm_PositivityTheory_KB_BlockInvariants_ev_cmap
import Theorems.hex_bc.hex_1e.Thm_PositivityTheory_KB_BlockInvariants_intS_pull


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
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution (hT : TBlk) {d n q : ℕ} (ω : Form (HS L (d * n)) q) (z : Chn (Gm L n) q) :
    ev (emb L (d * n)) (intP ω) (one L (d * n)) (cmap (psi (𝓞 L) d n) q z) =
      ev (emb L n) (intP (pullF ω (blkL d n) 0)) (one L n) z := by
  rw [ev_cmap]
  simp only [ev]
  apply Finsupp.sum_congr
  intro g _
  congr 1
  unfold intP
  rw [← intS_pull]
  congr 1
  funext j
  simp only [MonoidHom.comp_apply, add_zero]
  exact hT L d n _
end PositivityTheory.KB.BlockInvariants
