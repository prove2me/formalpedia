-- Prove2me | Theorems.hex_33.hex_4a.Thm_GlobalTheory_LocGL_UnitaryOrder_norm_eq_one_of_isUnitarisable
-- name    : GlobalTheory.LocGL.UnitaryOrder.norm_eq_one_of_isUnitarisable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:15:20.269424+00:00
-- url     : https://prove2.me/theorems/334a0a3d-0cdc-5c1b-86ba-15c16b592701
-- title:
--   Unitary Order: norm eq one of is Unitarisable
-- statement:
--   The Unitary Order construction uses the norm eq one of is Unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitarisableSegmentTwistPrecedesAddOneLe.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitarisableSegmentTwistPrecedesAddOneLe.lean#L20-L30

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_a6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubquotient
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnitaryOrder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.UnitaryOrder.norm_eq_one_of_isUnitarisable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] [Nontrivial X]
    {ρ : Representation ℂ G X} (hU : IsUnitarisable ρ) {g : G} {c : ℂ} (hc : ∀ v, ρ g v = c • v) : ‖c‖ = 1 := by sorry
