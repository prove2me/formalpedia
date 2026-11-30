-- Prove2me | Theorems.hex_1e.hex_74.Thm_LateralTheory_E_LeafConeExactPf_pre_inr_eq_zero
-- name    : LateralTheory.E.LeafConeExactPf.pre_inr_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:35.690632+00:00
-- url     : https://prove2.me/theorems/1e745a86-12f1-55a1-8614-e27fb44242e8
-- title:
--   Leaf Cone Exact Pf: pre inr eq zero
-- statement:
--   The Leaf Cone Exact Pf construction uses the pre inr eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeExactPf.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeExactPf.lean#L12-L22

import Definitions.hex_16.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafConeExactPf
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)

theorem LateralTheory.E.LeafConeExactPf.pre_inr_eq_zero (c : Cocycle (mappingCone φ) M n) :
    CohomologyClass.mk (zcomp (Cocycle.ofHom φ) (zcomp (Cocycle.ofHom (mappingCone.inr φ)) c (zero_add n))
      (zero_add n)) = 0 := by sorry
