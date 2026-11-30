-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.tk_pz_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:18.405438+00:00
-- url     : https://prove2.me/submissions/c74a774d-fce8-4ed7-880e-d8baaddd0543

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {Y : Type}
variable (v : Y → Y) (f : ℕ → Y)
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (m : ℕ) {i : ℕ} (hi : i ≤ m) (g : ℕ → Y) :
    tk (m + 2) (pz v i (ext (tk (m + 1) g))) = tk (m + 2) (pz v i g) := by
  funext j
  simp only [tk, pz, ext]
  have := j.isLt
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) | (congr 2; omega)
end PositivityTheory.KB.AffineStabilizerVanishing
