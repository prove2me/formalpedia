-- Prove2me | Theorems.hex_11.hex_00.Thm_LateralTheory_CohomologicalPurity_sq_iso
-- name    : LateralTheory.CohomologicalPurity.sq_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:57.247309+00:00
-- url     : https://prove2.me/theorems/11007e7d-89a6-59ac-8e3c-d50f6c4968fb
-- title:
--   Cohomological Purity: sq iso
-- statement:
--   The Cohomological Purity construction uses the sq iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L35-L41

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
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

theorem LateralTheory.CohomologicalPurity.sq_iso {X' X : Scheme.{0}} (f : X' ⟶ X) (V W : X.Opens) (V' W' : X'.Opens) (e : V = W) (e' : V' = W')
    (h1 : V' ≤ f ⁻¹ᵁ V) (h2 : W' ≤ f ⁻¹ᵁ W) :
    sch.map (f.resLE V V' h1) ≫ sch.map (X.isoOfEq e).hom = sch.map (X'.isoOfEq e').hom ≫ sch.map (f.resLE W W' h2) := by sorry
