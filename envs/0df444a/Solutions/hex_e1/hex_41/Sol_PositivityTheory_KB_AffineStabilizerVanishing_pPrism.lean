-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.pPrism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:03:07.748665+00:00
-- url     : https://prove2.me/submissions/34d53edb-2f5c-4899-9633-4bfd190fc115

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
import Theorems.hex_2b.hex_32.Thm_PositivityTheory_KB_AffineStabilizerVanishing_tk_ext
import Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_prismH
import Theorems.hex_d6.hex_14.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_neg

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
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution : PPrism := by
  intro H Y _ _ v hv m F hFi hF
  refine ⟨fun y => -prismH v m F y, ?_, ?_⟩
  · intro h y
    simp only [prismH, neg_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hFi h (tk (m + 2) (pz v i (ext y)))]
    congr 1
    funext j
    simp only [tk, pz, ext]
    split_ifs <;> simp [hv]
  · intro y
    rw [dC_neg]
    have e := dC_prismH v m F hF (ext y)
    rw [tk_ext] at e
    have e2 : tk (m + 2) (fun j => v (ext y j)) = v ∘ y := by
      funext j
      exact congrArg v (congrFun (tk_ext y) j)
    rw [e, e2]
    ring
end PositivityTheory.KB.AffineStabilizerVanishing
