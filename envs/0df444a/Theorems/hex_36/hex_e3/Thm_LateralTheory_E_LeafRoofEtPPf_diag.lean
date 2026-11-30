-- Prove2me | Theorems.hex_36.hex_e3.Thm_LateralTheory_E_LeafRoofEtPPf_diag
-- name    : LateralTheory.E.LeafRoofEtPPf.diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:14.668163+00:00
-- url     : https://prove2.me/theorems/36e37ddf-a5db-5c10-a277-afef481ec823
-- title:
--   Leaf Roof Et PPf: diag
-- statement:
--   The Leaf Roof Et PPf construction uses the diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPPf.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPPf.lean#L8-L18

import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPPf

theorem LateralTheory.E.LeafRoofEtPPf.diag {C D : Type} [CommRing C] [CommRing D] [Algebra C D] [Algebra.Etale C D] :
    ∃ e : D ⊗[C] D, IsIdempotentElem e ∧ Algebra.TensorProduct.lmul' C e = 0 ∧
      ∀ x, Algebra.TensorProduct.lmul' C x = 0 → x ∈ Ideal.span {e} := by sorry
