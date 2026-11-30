-- Prove2me | Theorems.hex_12.hex_e6.Thm_LateralTheory_E_SpecLimPf_cone_app_none
-- name    : LateralTheory.E.SpecLimPf.cone_app_none
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:31.04282+00:00
-- url     : https://prove2.me/theorems/12e63661-cbcd-5cdd-968a-abc20b87ce66
-- title:
--   Spec Lim Pf: cone app none
-- statement:
--   The Spec Lim Pf construction uses the cone app none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L34-L36

import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SpecLimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SpecLimPf
open LateralTheory.E.LevelsGenPf

theorem LateralTheory.E.SpecLimPf.cone_app_none {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (φ : A →+* A') (χ : A →+* B) {ι : Type}
    (l : ι → (A' →+* B)) (hl : ∀ i, (l i).comp φ = χ) (T : Scheme.{0}) (x : T ⟶ Spec (CommRingCat.of B)) :
    ((coneOf φ χ l hl).π.app none).app (op T) x = x ≫ Spec.map (CommRingCat.ofHom χ) := by sorry
