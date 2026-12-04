-- Prove2me | Theorems.hex_26.hex_89.Thm_GlobalTheory_PeriodFormCompare_exists_isCentred_iff
-- name    : GlobalTheory.PeriodFormCompare.exists_isCentred_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:00.204254+00:00
-- url     : https://prove2.me/theorems/2689f716-07ec-51a9-9610-080f72f2e8cb
-- title:
--   Period Form Compare: exists is Centred iff
-- statement:
--   The Period Form Compare construction uses the exists is Centred iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L245-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPsiCoordOfIsPsiCoord.lean#L245-L255

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsLocalRing R] {C : Type} [NormedField C]
variable {φ : FractionRing R →+* C}

theorem GlobalTheory.PeriodFormCompare.exists_isCentred_iff (f : R →+* C) :
    (∃ φ : FractionRing R →+* C, IsCentred φ ∧ φ.comp (algebraMap R (FractionRing R)) = f) ↔
      Function.Injective f ∧ (∀ r, ‖f r‖ ≤ 1) ∧ ∀ r ∈ maximalIdeal R, ‖f r‖ < 1 := by sorry
