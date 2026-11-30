-- Prove2me | Theorems.hex_42.hex_e8.Thm_LateralTheory_E_LeafExcPf_cone_coker
-- name    : LateralTheory.E.LeafExcPf.cone_coker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:01.789137+00:00
-- url     : https://prove2.me/theorems/42e8692d-37ab-550f-bf4c-13f63a218e0f
-- title:
--   Leaf Exc Pf: cone coker
-- statement:
--   The Leaf Exc Pf construction uses the cone coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L12-L20

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf

theorem LateralTheory.E.LeafExcPf.cone_coker (hA1 : A1) (R : Type) [CommRing R] (F : Shv R) {K L : Cx R} (a : K ⟶ L)
    (ha : ∀ n, Mono (a.f n)) (n : ℤ) :
    Function.Bijective (HK.pull R (mappingCone.descShortComplex
      (ShortComplex.mk a (cokernel.π a) (cokernel.condition a))) F n) := by sorry
