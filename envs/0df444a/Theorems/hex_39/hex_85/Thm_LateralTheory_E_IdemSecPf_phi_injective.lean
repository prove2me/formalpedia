-- Prove2me | Theorems.hex_39.hex_85.Thm_LateralTheory_E_IdemSecPf_phi_injective
-- name    : LateralTheory.E.IdemSecPf.phi_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:10.697835+00:00
-- url     : https://prove2.me/theorems/39855abb-6979-56bf-ae4e-4cb6d17321a2
-- title:
--   Idem Sec Pf: phi injective
-- statement:
--   The Idem Sec Pf construction uses the phi injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L9-L15

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_ad.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_IdemSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.SysFMPf
open LateralTheory LateralTheory.E LateralTheory.E.IdemSecPf

theorem LateralTheory.E.IdemSecPf.phi_injective {P : Scheme.{0}} [CompactSpace P] [QuasiSeparatedSpace P] {W : Type} [CommRing W]
    (w : Spec (CommRingCat.of W) ⟶ P) : Function.Injective (phi w) := by sorry
