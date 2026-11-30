-- Prove2me | Theorems.hex_07.hex_11.Thm_LateralTheory_E_LeafOneExistsPf_CocycleOfSec_phi_freeGen
-- name    : LateralTheory.E.LeafOneExistsPf.CocycleOfSec.phi_freeGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:37.91755+00:00
-- url     : https://prove2.me/theorems/071195ae-ff86-5004-bdd0-fbd06b0ba132
-- title:
--   Cocycle Of Sec: phi free Gen
-- statement:
--   The Cocycle Of Sec construction uses the phi free Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L42-L49

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec

theorem LateralTheory.E.LeafOneExistsPf.CocycleOfSec.phi_freeGen (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (U : Scheme.{0}) (x : Sx E 0 U) :
    ((phi R F E s hs).hom.app (op U)).hom (freeGen R _ U x) = s U ⟨x⟩ := by sorry
