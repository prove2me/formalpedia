-- Prove2me | Theorems.hex_3d.hex_6f.Thm_LateralTheory_E_LeafQuotEtPf_ideal_zero_le_ker_constant_coeff
-- name    : LateralTheory.E.LeafQuotEtPf.ideal_zero_le_ker_constant_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:48.292776+00:00
-- url     : https://prove2.me/theorems/3d6f1a62-dfe1-58b5-90be-4c1c0be7e717
-- title:
--   Leaf Quot Et Pf: ideal zero le ker constant coeff
-- statement:
--   The Leaf Quot Et Pf construction uses the ideal zero le ker constant coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L24-L26

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf

theorem LateralTheory.E.LeafQuotEtPf.ideal_zero_le_ker_constant_coeff {d : ℕ} {C : Type} [CommRing C] :
    J0 d C ≤ RingHom.ker (MvPolynomial.constantCoeff (R := C) (σ := Fin d)) := by sorry
