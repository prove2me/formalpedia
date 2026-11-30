-- Prove2me | Theorems.hex_3e.hex_7a.Thm_LateralTheory_CohomologicalPurity_off_map_comp
-- name    : LateralTheory.CohomologicalPurity.off_map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:09.276959+00:00
-- url     : https://prove2.me/theorems/3e7adb83-6e7a-5287-a5d9-fac24ffe2503
-- title:
--   Cohomological Purity: off map comp
-- statement:
--   The Cohomological Purity construction uses the off map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L35-L42

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.off_map_comp {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (I : Ideal A) (g : A →+* R)
    (ψ : R →+* R') : off R' (I.map (ψ.comp g)) = Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ off R (I.map g) := by sorry
