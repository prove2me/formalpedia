-- Prove2me | Theorems.hex_07.hex_b0.Thm_LateralTheory_E_IntFibPf_isPushout_quot
-- name    : LateralTheory.E.IntFibPf.isPushout_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:06.910915+00:00
-- url     : https://prove2.me/theorems/07b0a360-d7cf-5a8d-9109-91d06d98e9f3
-- title:
--   Int Fib Pf: is Pushout quot
-- statement:
--   The Int Fib Pf construction uses the is Pushout quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L21-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntFibPf.lean#L21-L48

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_50.hex_4b.Def_Development_EtaleCohomology_EtaleSheaves_IntFibPf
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
open LateralTheory LateralTheory.E LateralTheory.E.IntFibPf

theorem LateralTheory.E.IntFibPf.isPushout_quot (A : Type) [CommRing A] [IsLocalRing A] {B : CommRingCat.{0}} (ψ : CommRingCat.of A ⟶ B) :
    IsPushout ψ (CommRingCat.ofHom (IsLocalRing.residue A))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map ψ.hom)))
      (CommRingCat.ofHom (Ideal.quotientMap ((IsLocalRing.maximalIdeal A).map ψ.hom) ψ.hom Ideal.le_comap_map
        : IsLocalRing.ResidueField A →+* _)) := by sorry
