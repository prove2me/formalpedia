-- Prove2me | Theorems.hex_40.hex_5f.Thm_LateralTheory_E_SpecLimPf_cone_app_some
-- name    : LateralTheory.E.SpecLimPf.cone_app_some
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:53.317844+00:00
-- url     : https://prove2.me/theorems/405f48eb-3df6-531b-aecf-d66a9cbea823
-- title:
--   Spec Lim Pf: cone app some
-- statement:
--   The Spec Lim Pf construction uses the cone app some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean#L38-L40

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

theorem LateralTheory.E.SpecLimPf.cone_app_some {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (φ : A →+* A') (χ : A →+* B) {ι : Type}
    (l : ι → (A' →+* B)) (hl : ∀ i, (l i).comp φ = χ) (T : Scheme.{0}) (x : T ⟶ Spec (CommRingCat.of B)) (i : ι) :
    ((coneOf φ χ l hl).π.app (some i)).app (op T) x = x ≫ Spec.map (CommRingCat.ofHom (l i)) := by sorry
