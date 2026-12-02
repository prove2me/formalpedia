-- Prove2me | solution 1 for LateralTheory.E.HensIntPf.HensInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:40.811595+00:00
-- url     : https://prove2.me/submissions/29b19f83-b9a8-404e-9b94-4c6ee9279eac

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_0b.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_HensIntPf
import Theorems.hex_17.hex_e1.Thm_LateralTheory_E_HensIntPf_hens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.HensIntPf
namespace LateralTheory.E.HensIntPf
theorem _root_.solution : LateralTheory.E.t_E3Cut.HensInt := by
  intro A B _ _ _ _ f hf hid
  letI : Algebra A B := f.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hf⟩
  exact ⟨hens A B hid⟩
end LateralTheory.E.HensIntPf
