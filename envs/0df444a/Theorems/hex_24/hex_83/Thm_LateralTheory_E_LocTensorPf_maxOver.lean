-- Prove2me | Theorems.hex_24.hex_83.Thm_LateralTheory_E_LocTensorPf_maxOver
-- name    : LateralTheory.E.LocTensorPf.maxOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:09.472816+00:00
-- url     : https://prove2.me/theorems/24833c00-ed6e-5f4d-9e54-eb0ef76893a4
-- title:
--   Loc Tensor Pf: max Over
-- statement:
--   The Loc Tensor Pf construction uses the max Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L46-L71

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing

theorem LateralTheory.E.LocTensorPf.maxOver {A X B Z : CommRingCat.{0}} (x : A ⟶ X) (b : A ⟶ B) (u : X ⟶ Z) (v : B ⟶ Z) (hp : IsPushout x b u v)
    [IsLocalRing A] [IsLocalRing X] [IsLocalRing B] (hx : IsLocalHom x.hom) (hb : b.hom.IsIntegral)
    (M : Ideal Z) (hM : M.IsMaximal) :
    maximalIdeal X ≤ M.comap u.hom ∧ maximalIdeal B ≤ M.comap v.hom := by sorry
