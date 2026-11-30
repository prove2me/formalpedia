-- Prove2me | Theorems.hex_48.hex_a3.Thm_PositivityTheory_RgUd_UOrder_norm_eq_one_of_unitCC
-- name    : PositivityTheory.RgUd.UOrder.norm_eq_one_of_unitCC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:25:28.201245+00:00
-- url     : https://prove2.me/theorems/48a3dfde-8322-5041-8c9a-79958c7d9737
-- title:
--   UOrder: norm eq one of unit CC
-- statement:
--   The UOrder construction uses the norm eq one of unit CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/NormEqOneOfIsUnitarisableU.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/NormEqOneOfIsUnitarisableU.lean#L20-L27

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_a6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubquotient
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_89.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_NormEqOneOfIsUnitarisableU
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.UOrder
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnitaryOrder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.UOrder.norm_eq_one_of_unitCC {N : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
    {ρ : Representation ℂ (GL (Fin N) k) X} (hU : UnitCC ρ) {z : kˣ} {c : ℂ}
    (hc : ∀ v, ρ (GeneralLinearGroup.scalar (Fin N) z) v = c • v) : ‖c‖ = 1 := by sorry
