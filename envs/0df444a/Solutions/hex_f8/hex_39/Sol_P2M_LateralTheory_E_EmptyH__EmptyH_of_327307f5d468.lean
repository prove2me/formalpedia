-- Prove2me | solution 1 for P2M_LateralTheory_E_EmptyH__EmptyH_of_327307f5d468
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:57.954888+00:00
-- url     : https://prove2.me/submissions/59b16371-157d-4a91-91ff-7677589a0ea2

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_ce.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_EmptyH2
import Theorems.hex_b7.hex_eb.Thm_P2M_LateralTheory_E_EmptyH__h_empty_db0d68df0d5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.EmptyH₂
namespace LateralTheory.E.EmptyH₂
theorem _root_.solution : LateralTheory.E.InjStepPf.EmptyH := by
  intro hH q X S p U hU i n x
  have : IsEmpty U := ⟨fun u => by
    have h : (u.1 : S) ∈ (U : Set S) := u.2
    rw [hU] at h; exact h⟩
  have : IsEmpty (overO p U) := ⟨fun z => isEmptyElim ((pullback.snd p U.ι).base z)⟩
  exact h_empty hH _ _ n x
end LateralTheory.E.EmptyH₂
