-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.AICExt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:04:01.287083+00:00
-- url     : https://prove2.me/submissions/4bdb59ad-d392-4443-b0e2-356f1db6968e

import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bd.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension
import Theorems.hex_da.hex_c8.Thm_LateralTheory_E_AICExtPf_fm_injective
import Theorems.hex_5c.hex_f7.Thm_LateralTheory_E_AICExtPf_fm_isIntegral
import Theorems.hex_39.hex_87.Thm_LateralTheory_E_AICExtPf_of_comp
import Theorems.hex_f8.hex_ba.Thm_LateralTheory_E_AICExtPf_lim_aic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
namespace LateralTheory.E.AICExtPf
theorem _root_.solution : LateralTheory.E.t_E3Cut.AICExt := by
  intro C
  refine ⟨CommRingCat.of (Lim C), CommRingCat.ofHom (Ring.DirectLimit.of _ (fun i j h => fm C i j h) 0),
    ?_, ?_, lim_aic C⟩
  · intro x
    obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
    obtain ⟨p, hp, hy⟩ := fm_isIntegral C 0 n (Nat.zero_le n) y
    refine ⟨p, hp, ?_⟩
    change eval₂ (Ring.DirectLimit.of _ (fun i j h => fm C i j h) 0) _ p = 0
    rw [← of_comp C 0 n (Nat.zero_le n), ← hom_eval₂, hy, map_zero]
  · exact Ring.DirectLimit.of_injective (fun i j h => fm C i j h) (fm_injective C) 0
end LateralTheory.E.AICExtPf
